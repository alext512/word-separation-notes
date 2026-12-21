import WSA.Partition.Boxes

/-! Finite matching by induction on the set of rows. Tight sets are split off first. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Partition

variable {Q : Type} {S A B : Finset Q} {t : Q → Finset Q} {f g : Q → Q}

def Valid (S : Finset Q) (t : Q → Finset Q) : Prop :=
  ∀ C ⊆ S, C.card ≤ (C.biUnion t).card

def Assign (S : Finset Q) (t : Q → Finset Q) (f : Q → Q) : Prop :=
  (∀ i ∈ S, f i ∈ t i) ∧ (∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j)

theorem glue (a : Assign A t f) (b : ∀ i ∈ A, f i ∈ B)
    (g' : Assign (S \ A) (fun i => t i \ B) g) :
    Assign S t (fun i => if i ∈ A then f i else g i) := by
  simp only [Assign]
  constructor
  · intro i hi
    split
    · exact a.1 _ ‹_›
    · exact (mem_sdiff.mp (g'.1 i (mem_sdiff.mpr ⟨hi, ‹_›⟩))).1
  · intro i hi j hj
    by_cases ci : i ∈ A <;> by_cases cj : j ∈ A
    · rw [if_pos ci, if_pos cj]
      exact a.2 i ci j cj
    · rw [if_pos ci, if_neg cj]
      intro e
      exact False.elim ((mem_sdiff.mp (g'.1 j (mem_sdiff.mpr ⟨hj, cj⟩))).2 (e ▸ b i ci))
    · rw [if_neg ci, if_pos cj]
      intro e
      exact False.elim ((mem_sdiff.mp (g'.1 i (mem_sdiff.mpr ⟨hi, ci⟩))).2 (e.symm ▸ b j cj))
    · rw [if_neg ci, if_neg cj]
      exact g'.2 i (mem_sdiff.mpr ⟨hi, ci⟩) j (mem_sdiff.mpr ⟨hj, cj⟩)

theorem avoid (h : Valid S t) (u : A ⊆ S) (e : A.card = (A.biUnion t).card) :
    Valid (S \ A) (fun i => t i \ A.biUnion t) := by
  intro C hc
  have eq : C.biUnion (fun i => t i \ A.biUnion t) = C.biUnion t \ A.biUnion t := by
    ext x
    simp only [mem_biUnion, mem_sdiff]
    constructor
    · rintro ⟨i, hi, hx, ne⟩
      exact ⟨⟨i, hi, hx⟩, ne⟩
    · rintro ⟨⟨i, hi, hx⟩, ne⟩
      exact ⟨i, hi, hx, ne⟩
  have z := h (C ∪ A) (union_subset (hc.trans sdiff_subset) u)
  have d : Disjoint C A := disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp (hc h1)).2 h2
  have union_eq : (C ∪ A).biUnion t = C.biUnion t ∪ A.biUnion t := by
    ext x
    simp only [mem_biUnion, mem_union]
    constructor
    · rintro ⟨i, hi|hi, hix⟩
      · exact Or.inl ⟨i,hi,hix⟩
      · exact Or.inr ⟨i,hi,hix⟩
    · rintro (⟨i, hi, hix⟩|⟨i, hi, hix⟩)
      · exact ⟨i,Or.inl hi,hix⟩
      · exact ⟨i,Or.inr hi,hix⟩
  rw [card_union_of_disjoint d, union_eq, e] at z
  rw [eq]
  have r := card_sdiff_add_card (C.biUnion t) (A.biUnion t)
  omega

theorem matching (h : Valid S t) : ∃ f, Assign S t f := by
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with s|⟨x, hx⟩
    · subst S
      exact ⟨id, by simp [Assign]⟩
    by_cases tight : ∃ A, A ⊂ S ∧ A.Nonempty ∧ A.card = (A.biUnion t).card
    · obtain ⟨A, a, ⟨y, hy⟩, e⟩ := tight
      have l : S \ A ⊂ S := ⟨sdiff_subset, fun z => (mem_sdiff.mp (z (a.1 hy))).2 hy⟩
      obtain ⟨f, hf⟩ := ih A a (show Valid A t from fun C c => h C (c.trans a.1))
      obtain ⟨g, hg⟩ := ih (S \ A) l (avoid h a.1 e)
      exact ⟨_, glue hf (fun i hi => mem_biUnion.mpr ⟨i, hi, hf.1 i hi⟩) hg⟩
    have m := h {x} (singleton_subset_iff.mpr hx)
    rw [singleton_biUnion, card_singleton] at m
    obtain ⟨y, hy⟩ := Finset.card_pos.mp m
    have h' : Valid (S \ {x}) (fun i => t i \ {y}) := by
      intro C hc
      rcases C.eq_empty_or_nonempty with rfl|cn
      · simp
      have css : C ⊂ S := ⟨hc.trans sdiff_subset, fun z =>
        (mem_sdiff.mp (hc (z hx))).2 (mem_singleton_self _)⟩
      have st := lt_of_le_of_ne (h C css.1) (fun e => tight ⟨C, css, cn, e⟩)
      have inc : C.biUnion t ⊆ C.biUnion (fun i => t i \ {y}) ∪ {y} := by
        intro j hj
        obtain ⟨i, hi, e⟩ := mem_biUnion.mp hj
        by_cases jy : j ∈ ({y} : Finset Q)
        · exact mem_union_right _ jy
        · exact mem_union_left _ (mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨e, jy⟩⟩)
      have p := (card_le_card inc).trans (card_union_le _ _)
      rw [card_singleton] at p
      omega
    have l : S \ {x} ⊂ S := ⟨sdiff_subset, fun z =>
      (mem_sdiff.mp (z hx)).2 (mem_singleton_self _)⟩
    obtain ⟨g, hg⟩ := ih _ l h'
    have a : Assign {x} t (fun _ => y) := by simp [Assign, hy]
    exact ⟨_, glue a (fun _ _ => mem_singleton_self _) hg⟩

end Partition

end
end WSA
