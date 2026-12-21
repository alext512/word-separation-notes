import WSA.Variation.Cramer
import Mathlib.LinearAlgebra.Matrix.Block

/-! The simple-path recursion for adjugates by deletion of the first vertex. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Mean

open Matrix
variable {Q : Type} [Fintype Q] [DecidableEq Q]

abbrev Rest (i : Q) := {j : Q // j ≠ i}

def remove (A : Matrix Q Q ℚ) (i : Q) : Matrix (Rest i) (Rest i) ℚ :=
  A.submatrix Subtype.val Subtype.val

theorem remove_card (i : Q) : Fintype.card (Rest i) + 1 = Fintype.card Q := by
  have t := Fintype.card_subtype_compl (fun j => j = i)
  have e : Fintype.card {j : Q // j = i} = 1 := by simp
  have p := Fintype.card_pos_iff.mpr (show Nonempty Q from ⟨i⟩)
  rw [e] at t
  change Fintype.card (Rest i) = _ at t
  omega

theorem det_row (A : Matrix Q Q ℚ) (i : Q)
    (h : ∀ j, A i j = if j=i then 1 else 0) : A.det = (remove A i).det := by
  let p := fun j => j = i
  have u : A.toBlock p (fun j => ¬p j) = 0 := by
    ext j k
    change A j.val k.val = 0
    rw [show j.val = i from j.property,h,if_neg k.property]
  letI : Fintype {j : Q // p j} := Subtype.fintype p
  have v : (A.toBlock p p).det = 1 := by
    rw [Matrix.det_eq_elem_of_card_eq_one (by simp [p]) (⟨i,rfl⟩ : {j // p j})]
    change A i i = 1
    rw [h,if_pos rfl]
  rw [Matrix.det_toBlock A p,u,Matrix.det_fromBlocks_zero₁₂,v,one_mul]
  rfl

theorem adj_diag (A : Matrix Q Q ℚ) (i : Q) :
    A.adjugate i i = (remove A i).det := by
  rw [Matrix.adjugate_apply,det_row _ i (by intro j; simp [Pi.single_apply])]
  congr 1
  ext j k
  change A.updateRow i _ j.val k.val = _
  rw [Matrix.updateRow_apply,if_neg j.property]
  rfl

omit [Fintype Q] in
theorem remove_sub (A : Matrix Q Q ℚ) (i : Q) :
    remove (1-A) i = 1-remove A i := by
  ext x y
  simp [remove,Matrix.one_apply,Subtype.ext_iff]

theorem adj_step (M : Matrix Q Q ℚ) (i : Q) (j : Rest i) :
    (1-M).adjugate i j.val =
      ∑ k : Rest i, M i k.val * (1-remove M i).adjugate k j := by
  let A := (1-M).updateRow j.val (Pi.single i (1:ℚ))
  let C := A.submatrix (swap i j.val) id
  have v : C.det = - (1-M).adjugate i j.val := by
    rw [Matrix.adjugate_apply]
    unfold C
    rw [Matrix.det_permute,Perm.sign_swap j.property.symm]
    simp [A]
  have row : ∀ k, C i k = if k=i then 1 else 0 := by
    intro k
    simp [C,A,Pi.single_apply]
  let w (k : Rest i) := M i k.val
  have e : remove C i = (1-remove M i).updateRow j ((-1:ℚ) • w) := by
    ext x y
    rw [← remove_sub,Matrix.updateRow_apply]
    change A (swap i j.val x.val) y.val = if x=j then _ else (1-M) x.val y.val
    by_cases g : x=j
    · subst x
      rw [if_pos rfl,swap_apply_right]
      simp only [A,Matrix.updateRow_apply,if_neg j.property.symm,Matrix.sub_apply,
        Matrix.one_apply,if_neg y.property.symm,zero_sub,Pi.smul_apply,smul_eq_mul,neg_one_mul,w]
    · have a : x.val ≠ j.val := fun e => g (Subtype.ext e)
      rw [if_neg g,swap_apply_of_ne_of_ne x.property a]
      simp [A,Matrix.updateRow_apply,a]
  have z : ((1-remove M i).updateRow j w).det =
      ∑ k : Rest i, M i k.val * (1-remove M i).adjugate k j := by
    rw [← Matrix.cramer_transpose_apply,Matrix.cramer_eq_adjugate_mulVec,
      ← Matrix.adjugate_transpose,Matrix.mulVec,dotProduct]
    apply sum_congr rfl
    intro k _
    exact mul_comm _ _
  rw [det_row C i row,e,Matrix.det_updateRow_smul,z,neg_one_mul] at v
  exact neg_injective v.symm

end Mean

end
end WSA
