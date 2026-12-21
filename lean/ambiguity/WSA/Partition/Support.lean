import WSA.Partition.Matching
import Mathlib.Data.Fintype.Sum

/-! The permutation contained in a square support of full partition rank. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Partition

variable {Q : Type} [Fintype Q] {A : Mat Q}

def neighbors (A : Mat Q) (i : Q) : Finset Q := univ.filter fun j => 0 < A i j

theorem cover_order (A : Mat Q) (S : Finset Q) :
    width A ≤ (univ \ S).card + (S.biUnion (neighbors A)).card := by
  let R := univ \ S
  let C := S.biUnion (neighbors A)
  let X : Matrix Q (R ⊕ C) ℕ := Matrix.of fun i k =>
    Sum.elim (fun r : R => if i = r.val then 1 else 0)
      (fun c : C => if i ∈ S then A i c.val else 0) k
  let Y : Matrix (R ⊕ C) Q ℕ := Matrix.of fun k j =>
    Sum.elim (fun r : R => A r.val j) (fun c : C => if c.val = j then 1 else 0) k
  have eq : X * Y = A := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    change (∑ r : R, (if i = r.val then 1 else 0) * A r.val j) +
      (∑ c : C, (if i ∈ S then A i c.val else 0) * (if c.val = j then 1 else 0)) = A i j
    rw [sum_coe_sort R (fun r => (if i = r then 1 else 0) * A r j),
      sum_coe_sort C (fun c => (if i ∈ S then A i c else 0) * (if c = j then 1 else 0))]
    simp only [ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
      sum_ite_eq, sum_ite_eq']
    by_cases h : i ∈ S
    · by_cases p : 0 < A i j
      · have c : j ∈ C := mem_biUnion.mpr ⟨i, h, mem_filter.mpr ⟨mem_univ _,p⟩⟩
        simp [R,h,c]
      · simp [R,h,Nat.eq_zero_of_not_pos p]
    · simp [R,h]
  have e := width_mul X Y
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at e
  rw [eq] at e
  exact e

theorem hall (h : Fintype.card Q ≤ width A) : Valid univ (neighbors A) := by
  intro S hs
  have z := h.trans (cover_order A S)
  have e := card_sdiff_add_card_eq_card hs
  rw [card_univ] at e
  omega

theorem permutation (b : Bits A) (h : Fintype.card Q ≤ width A) :
    ∃ f : Equiv.Perm Q, ∀ i, A i (f i) = 1 := by
  obtain ⟨f, hf, inj⟩ := matching (hall h)
  have m : Function.Injective f := fun i j => inj i (mem_univ _) j (mem_univ _)
  have p := (Fintype.bijective_iff_injective_and_card f).mpr ⟨m,rfl⟩
  refine ⟨Equiv.ofBijective f p, ?_⟩
  intro i
  exact le_antisymm (b _ _) (mem_filter.mp (hf i (mem_univ _))).2

end Partition

end
end WSA
