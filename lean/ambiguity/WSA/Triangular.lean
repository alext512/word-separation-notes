import WSA.Permutations
import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Fintype.Option

/-!
The extra coordinate of Option Q stores the subtracted constant.
Both row and column tests are needed for a partial nondeterministic table.
-/
namespace WSA
open ReversalCore
open scoped Classical
noncomputable section

variable {Q I : Type} [Fintype Q] [Fintype I] {m : ℕ}

theorem triangular_test (size : Fintype.card Q + 1 < m)
    (L : Matrix (Fin m) Q ℕ) (R : Matrix Q (Fin m) ℕ) {c : ℕ}
    (diag : ∀ i, (L*R) i i = c) (above : ∀ i j, i < j → (L*R) i j = 1) :
    c = 1 := by
  let X : Matrix (Fin m) (Option Q) ℚ :=
    Matrix.of fun i t => t.elim (-1) (fun k => (L i k : ℚ))
  let Y : Matrix (Option Q) (Fin m) ℚ :=
    Matrix.of fun t j => t.elim 1 (fun k => (R k j : ℚ))
  have entry (i j) : (X*Y) i j = -1 + ((L*R) i j : ℚ) := by
    rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_option]
    simp [X,Y,Nat.cast_sum]
  have low : (X*Y).rank ≤ Fintype.card Q + 1 := by
    simpa using (Matrix.rank_mul_le_left X Y).trans X.rank_le_card_width
  have tri : (X*Y).BlockTriangular OrderDual.toDual := by
    intro i j h
    rw [entry,above i j h]
    simp
  by_contra ne
  have nz : (X*Y).det ≠ 0 := by
    rw [Matrix.det_of_lowerTriangular _ tri]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [entry,diag]
    have hn : (c : ℚ) ≠ 1 := by exact_mod_cast ne
    intro he
    apply hn
    exact neg_add_eq_zero.mp he |>.symm
  have unit := (X*Y).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr nz)
  rw [Matrix.rank_of_isUnit _ unit,Fintype.card_fin] at low
  exact (not_le_of_gt size) low

/-- A list of decompositions, in traversal order. Distinctness and ordering
are only needed when realizing the deletions on the small NFA. -/
structure Cuts (B : Word) (m : ℕ) where
  pre : Fin m → Word
  post : Fin m → Word
  split : ∀ i, pre i ++ post i = B

variable {B : Word} {T : Tab Q} {U : Matrix Q I ℕ} {V : Matrix I Q ℕ}

def Cuts.skip (C : Cuts B m) (i j : Fin m) : Word := C.pre i ++ C.post j

theorem Cuts.diag (C : Cuts B m) (i : Fin m) : C.skip i i = B := C.split i

theorem Cuts.permutation (C : Cuts B m) (size : Fintype.card Q + 1 < m)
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
    apply triangular_test size P S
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
    apply triangular_test size P S
    · intro i
      rw [e,C.diag]
    · intro i j h
      rw [e]
      exact (del i j h).2 _

end
end WSA
