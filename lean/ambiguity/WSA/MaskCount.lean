import WSA.Enumeration
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Sum

/-! Counting by disjoint windows and bounding the two exceptional weight tails. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {k n r i : ℕ} {S R : Finset ℕ}

def avoid (k : ℕ) := (Finset.range k).powerset.filter (fun S => ¬ Marked k S)
def omissions (k : ℕ) := (Finset.Ico k (k+6)).powerset.erase {k,k+2,k+4}

theorem mem_avoid : S ∈ avoid k ↔ S ⊆ Finset.range k ∧ ¬ Marked k S := by
  rw [avoid,Finset.mem_filter,Finset.mem_powerset]

theorem omissions_card (k : ℕ) : (omissions k).card = 63 := by
  have t : ({k,k+2,k+4} : Finset ℕ) ∈ (Finset.Ico k (k+6)).powerset := by
    rw [Finset.mem_powerset]
    intro i hi
    simp at *
    omega
  rw [omissions,Finset.card_erase_of_mem t,Finset.card_powerset,Nat.card_Ico,
    Nat.add_sub_cancel_left]
  decide

theorem avoid_step (k : ℕ) : (avoid (k+6)).card ≤ (avoid k).card * 63 := by
  let L := Finset.range k
  let I := Finset.Ico k (k+6)
  have split (S : Finset ℕ) (g : S ∈ avoid (k+6)) :
      S ∩ L ∈ avoid k ∧ S ∩ I ∈ omissions k := by
    obtain ⟨_,bad⟩ := mem_avoid.mp g
    constructor
    · refine mem_avoid.mpr ⟨Finset.inter_subset_right,?_⟩
      rintro ⟨a,h,m⟩
      refine bad ⟨a,by omega,fun x hx => ?_⟩
      have l : x ∈ L := Finset.mem_range.mpr (by unfold Away at hx; omega)
      simpa only [Finset.mem_inter,l,and_true] using m x hx
    · refine Finset.mem_erase.mpr ⟨?_,Finset.mem_powerset.mpr Finset.inter_subset_right⟩
      intro e
      refine bad ⟨k,le_rfl,fun x hx => ?_⟩
      have l : x ∈ I := Finset.mem_Ico.mpr (by unfold Away at hx; omega)
      have t := Finset.ext_iff.mp e x
      simpa [l,flag] using t
  have merge (S : Finset ℕ) (g : S ∈ avoid (k+6)) :
      (S ∩ L) ∪ (S ∩ I) = S := by
    ext x
    simp only [Finset.mem_union,Finset.mem_inter,L,Finset.mem_range,I,Finset.mem_Ico]
    have h : x ∈ S → x < k+6 := fun p => Finset.mem_range.mp ((mem_avoid.mp g).1 p)
    by_cases v : x ∈ S
    · have := h v
      simp only [v,true_and,iff_true]
      omega
    · simp [v]
  rw [← omissions_card k,← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun S => (S ∩ L,S ∩ I))
  · intro S g
    exact Finset.mem_product.mpr (split S g)
  · intro S a R b e
    have r := Prod.mk.inj e
    exact (merge S a).symm.trans (by rw [r.1,r.2,merge R b])

theorem avoid_blocks (r n : ℕ) : (avoid (r+6*n)).card ≤ 2^r * 63^n := by
  induction n with
  | zero =>
    have t := Finset.card_filter_le (Finset.range r).powerset (fun S => ¬ Marked r S)
    simpa [avoid,Finset.card_powerset] using t
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,pow_succ,← Nat.mul_assoc]
    exact (avoid_step _).trans (Nat.mul_le_mul_right _ ih)

theorem avoid_bound (k : ℕ) : (avoid k).card ≤ 2^(k%6) * 63^(k/6) := by
  have h := avoid_blocks (k%6) (k/6)
  rwa [Nat.mod_add_div] at h

def light (k : ℕ) := (Finset.range 6).biUnion (fun i => Finset.powersetCard i (Finset.range k))
def heavy (k : ℕ) := (light k).image (fun S => Finset.range k \ S)

def tailSum (k : ℕ) := ∑ i ∈ Finset.range 6, k.choose i

theorem light_count (k : ℕ) : (light k).card ≤ tailSum k := by
  unfold light
  refine Finset.card_biUnion_le.trans ?_
  simp only [Finset.card_powersetCard,Finset.card_range,tailSum,le_refl]

theorem light_mem (h : S ⊆ Finset.range k) (s : S.card < 6) : S ∈ light k :=
  Finset.mem_biUnion.mpr ⟨_,Finset.mem_range.mpr s,Finset.mem_powersetCard.mpr ⟨h,rfl⟩⟩

theorem heavy_mem (h : S ⊆ Finset.range k) (s : k < S.card+6) : S ∈ heavy k := by
  have size := Finset.card_sdiff_add_card_inter (Finset.range k) S
  rw [Finset.inter_eq_right.mpr h,Finset.card_range] at size
  refine Finset.mem_image.mpr ⟨_,light_mem (S := Finset.range k \ S)
    Finset.sdiff_subset (by omega),?_⟩
  ext i
  simp only [Finset.mem_sdiff]
  exact ⟨fun p => Classical.byContradiction fun n => p.2 ⟨p.1,n⟩,fun p => ⟨h p,fun t => t.2 p⟩⟩

theorem all_masks (k : ℕ) :
    (Finset.range k).powerset ⊆ (masks k ∪ avoid k) ∪ (light k ∪ heavy k) := by
  intro S s
  have h := Finset.mem_powerset.mp s
  simp only [Finset.mem_union,mem_masks,mem_avoid]
  by_cases a : S.card < 6
  · exact Or.inr (Or.inl (light_mem h a))
  by_cases b : k < S.card+6
  · exact Or.inr (Or.inr (heavy_mem h b))
  by_cases m : Marked k S
  · exact Or.inl (Or.inl ⟨⟨fun _ p => Finset.mem_range.mp (h p),by omega,m⟩,by omega,by omega⟩)
  · exact Or.inl (Or.inr ⟨h,m⟩)

/-- An integral version, valid also below the eventual threshold. -/
theorem mask_count (k : ℕ) :
    2^k ≤ mCount k + 2^(k%6) * 63^(k/6) + 2*tailSum k := by
  have t := (Finset.card_le_card (all_masks k)).trans (Finset.card_union_le _ _)
  rw [Finset.card_powerset,Finset.card_range] at t
  have a := (Finset.card_union_le (masks k) (avoid k)).trans
    (Nat.add_le_add (le_refl (mCount k)) (avoid_bound k))
  have b : (heavy k).card ≤ tailSum k := Finset.card_image_le.trans (light_count k)
  have z := (Finset.card_union_le (light k) (heavy k)).trans (Nat.add_le_add (light_count k) b)
  omega

end
end WSA
