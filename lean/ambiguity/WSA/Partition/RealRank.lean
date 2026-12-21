import WSA.Partition.Iteration
import WSA.Invisible
import Mathlib.Data.Real.Basic

/-! V1 §11. The two real triangular arrays and the strict dimension inequality. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Partition

open ReversalCore

variable {Q I : Type} [Fintype Q] [Fintype I] {m : ℕ}

def array (L : Matrix (Fin m) Q ℕ) (R : Matrix Q (Fin m) ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => ((L*R) i j : ℝ) - 1

theorem dimension (L : Matrix (Fin m) Q ℕ) (R : Matrix Q (Fin m) ℕ) :
    (array L R).rank ≤ Fintype.card Q + 1 := by
  let X : Matrix (Fin m) (Option Q) ℝ :=
    Matrix.of fun i t => t.elim (-1) (fun k => (L i k : ℝ))
  let Y : Matrix (Option Q) (Fin m) ℝ :=
    Matrix.of fun t j => t.elim 1 (fun k => (R k j : ℝ))
  have entry : array L R = X*Y := by
    ext i j
    rw [array, Matrix.of_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_option]
    simp [X,Y,Nat.cast_sum,sub_eq_add_neg,add_comm]
  rw [entry]
  simpa using (Matrix.rank_mul_le_left X Y).trans X.rank_le_card_width

theorem real_test (size : Fintype.card Q + 1 < m)
    (L : Matrix (Fin m) Q ℕ) (R : Matrix Q (Fin m) ℕ) {c : ℕ}
    (diag : ∀ i, (L*R) i i = c) (above : ∀ i j, i < j → (L*R) i j = 1) :
    c = 1 := by
  have tri : (array L R).BlockTriangular OrderDual.toDual := by
    intro i j h
    simp [array,above i j h]
  by_contra ne
  have nz : (array L R).det ≠ 0 := by
    rw [Matrix.det_of_lowerTriangular _ tri]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [array, Matrix.of_apply, diag]
    apply sub_ne_zero.mpr
    exact_mod_cast ne
  have unit := (array L R).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr nz)
  have low := dimension L R
  rw [Matrix.rank_of_isUnit _ unit,Fintype.card_fin] at low
  exact (not_le_of_gt size) low

variable {B G e : Word} {T : Tab Q} {U : Matrix Q I ℕ} {V : Matrix I Q ℕ}

theorem restore (C : Cuts B m) (size : Fintype.card Q + 1 < m)
    (del : ∀ i j, i < j → PermMat (V * val T (C.skip i j) * U)) :
    PermMat (V * val T B * U) := by
  let L : Fin m → Matrix I Q ℕ := fun i => V * val T (C.pre i)
  let R : Fin m → Matrix Q I ℕ := fun j => val T (C.post j) * U
  have split (i j) : L i * R j = V * val T (C.skip i j) * U := by
    simp only [L,R,Cuts.skip,val_append,Matrix.mul_assoc]
  constructor
  · intro a
    let P : Matrix (Fin m) Q ℕ := Matrix.of fun i k => L i a k
    let S : Matrix Q (Fin m) ℕ := Matrix.of fun k j => row (R j) k
    have e (i j) : (P*S) i j = row (V * val T (C.skip i j) * U) a := by
      rw [← split,row_mul,Matrix.mul_apply]
      rfl
    apply real_test size P S
    · intro i
      rw [e,C.diag]
    · intro i j h
      rw [e]
      exact (del i j h).1 _
  · intro a
    let P : Matrix (Fin m) Q ℕ := Matrix.of fun i k => col (L i) k
    let S : Matrix Q (Fin m) ℕ := Matrix.of fun k j => R j k a
    have e (i j) : (P*S) i j = col (V * val T (C.skip i j) * U) a := by
      rw [← split,col_mul,Matrix.mul_apply]
      rfl
    apply real_test size P S
    · intro i
      rw [e,C.diag]
    · intro i j h
      rw [e]
      exact (del i j h).2 _

theorem identities (C : Cuts B m) {n : ℕ} (room : n+1 < m) (size : Fintype.card Q ≤ n)
    (ret : ReturnOn T (C.family G) e) :
    val T (choice n e G) = val T e ∧ val T (choice n e B) = val T e := by
  rcases ret with z|⟨J,f,small,X,Y,_,_,fac,perm⟩
  · simp [choice,val_append,z]
  have restored : PermMat (Y * val T B * X) := by
    refine restore C (lt_of_le_of_lt (Nat.add_le_add_right size 1) room) ?_
    intro i j h
    exact perm _ (List.mem_cons_of_mem _ (C.mem_family.mpr (.inr ⟨i,j,h,rfl⟩)))
  have good := perm G (by simp [Cuts.family])
  have le := small.trans size
  simp only [choice,val_power_gap fac,good.factorial le,restored.factorial le,
    Matrix.mul_one,fac,true_and]

theorem lemma_six (C : Cuts B m) (G : Word) (room : 3 ≤ m) :
    let n := m-2
    let H := C.family G
    let E := roundWord H n
    Made H E ((m.choose 2+3)^n) ∧
    ∀ (Q : Type) [Fintype Q], Fintype.card Q ≤ n → ∀ T : Tab Q, EU T →
      val T (choice n E G) = val T E ∧ val T (choice n E B) = val T E := by
  obtain ⟨_,made',ret⟩ := lemma_five (C.family G) (m-2)
  rw [C.length_family] at made'
  exact ⟨made',fun Q _ s T h => identities C (by omega) s (ret Q s T h)⟩

end Partition

end
end WSA
