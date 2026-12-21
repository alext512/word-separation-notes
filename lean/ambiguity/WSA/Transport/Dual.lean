import WSA.Transport.Mobility

/-! Tightness for the transpose with the local pattern 010101 on the finite working interval. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Transport

open Finset
variable {q k a b : ℕ} {S R : Finset ℕ} {N : Tab ℕ} {w : Word} {X Y : Set ℕ}

def DualMarked (k : ℕ) (S : Finset ℕ) : Prop :=
  ∃ a, a+6 ≤ k ∧ ∀ x, ¬ Away a x → (x ∈ S ↔ x=a+1 ∨ x=a+3 ∨ x=a+5)

def missing (k : ℕ) (S : Finset ℕ) := range k \ S

theorem missing_inside (k : ℕ) (S : Finset ℕ) : Within k (missing k S) :=
  fun _ m => mem_range.mp (mem_sdiff.mp m).1

theorem subset_range (h : Within k S) : S ⊆ range k := fun i m => mem_range.mpr (h i m)

theorem missing_twice (h : Within k S) : missing k (missing k S) = S :=
  Finset.sdiff_sdiff_eq_self (subset_range h)

theorem missing_size (h : Within k S) : (missing k S).card + S.card = k := by
  rw [missing,card_sdiff_add_card_eq_card (subset_range h),card_range]

theorem missing_mark (h : DualMarked k S) : Marked k (missing k S) := by
  obtain ⟨i,l,p⟩ := h
  refine ⟨i,l,fun x a => ?_⟩
  simp only [missing,mem_sdiff,mem_range,p x a,flag, Set.mem_insert_iff, Set.mem_singleton_iff]
  unfold Away at a
  omega

theorem clip (t : Tight N w X Y) (p : Pins N k w) :
    Tight N w (X ∩ work k) (Y ∩ work k) := by
  apply Tight.of_survival
  · ext j
    constructor
    · rintro ⟨i,⟨a,b⟩,e⟩
      exact ⟨t.out ▸ (show j ∈ after N w X from ⟨i,a,e⟩),p.inside b e⟩
    · rintro ⟨y,b⟩
      obtain ⟨i,a,e⟩ := (show j ∈ after N w X by rwa [t.out])
      have l : i < k := by
        by_contra! hi
        have h : j = i := (p i hi).out.unique e
        exact (not_le_of_gt (show j < k from b)) (h ▸ hi)
      exact ⟨i,⟨a,l⟩,e⟩
  · intro i hi
    by_cases m : i < k
    · obtain ⟨j,h,e⟩ := t.survives _ (fun x => hi ⟨x,m⟩)
      exact ⟨j,fun a => h a.1,e⟩
    · exact ⟨i,fun a => m a.2,(p i (by omega)).path⟩

theorem clip_missing (h : Within k S) : (↑(missing k S) : Set ℕ)ᶜ ∩ work k = ↑S := by
  ext i
  simp only [Set.mem_inter_iff,Set.mem_compl_iff,mem_coe,missing,mem_sdiff,mem_range,
    work,Set.mem_setOf]
  constructor
  · intro z
    exact by_contra fun a => z.1 ⟨z.2,a⟩
  · intro m
    exact ⟨fun z => z.2 m,h _ m⟩

theorem mobility_rev (hk : 11 ≤ k) (h : k ≤ q) (s : Within k S) (t : Within k R)
    (ms : DualMarked k S) (mt : DualMarked k R) (same : S.card = R.card) :
    ∃ w, List.length w ≤ cost q ∧ Pins (revTab (binaryTable q)) k w ∧
      Tight (revTab (binaryTable q)) w ↑S ↑R := by
  have eq : (missing k R).card = (missing k S).card := by
    have := missing_size s
    have := missing_size t
    omega
  obtain ⟨w,l,p,r⟩ := mobility hk h (missing_inside k R) (missing_inside k S)
    (missing_mark mt) (missing_mark ms) eq
  have e := clip r.rev p.rev
  rw [clip_missing s,clip_missing t] at e
  exact ⟨w.reverse,by simpa using l,p.rev,e⟩

end Transport

end
end WSA
