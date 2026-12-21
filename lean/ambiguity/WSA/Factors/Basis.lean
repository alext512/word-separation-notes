import WSA.Factors.Cycle

/-! Characteristic polynomials of rational endomorphisms via arbitrary finite bases. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Factors

open Matrix Polynomial LinearMap

variable {V W I J : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def chi (A : Module.End ℚ V) : ℚ[X] :=
  (toMatrix (Module.finBasis ℚ V) (Module.finBasis ℚ V) A).charpoly

theorem similar {A B P R : Matrix I I ℚ} (e : A * P = P * B) (h : P * R = 1) :
    A.charpoly = B.charpoly := by
  let c : Matrix I I ℚ →+* Matrix I I ℚ[X] := C.mapMatrix
  have he : A.charmatrix * c P = c P * B.charmatrix := by
    rw [charmatrix,charmatrix,Matrix.sub_mul,Matrix.mul_sub]
    change scalar I X * c P - c A * c P = c P * scalar I X - c P * c B
    rw [← map_mul,← map_mul,e,scalar_commute _ commute_X]
  have hi : c P * c R = 1 := by rw [← map_mul,h,map_one]
  have hi' : (c P).det * (c R).det = 1 := by rw [← Matrix.det_mul,hi,det_one]
  unfold Matrix.charpoly
  calc
    _ = (A.charmatrix * c P).det * (c R).det := by
      rw [det_mul,mul_assoc,hi',mul_one]
    _ = _ := by rw [he,det_mul,mul_comm (c P).det,mul_assoc,hi',mul_one]

omit [FiniteDimensional ℚ V] in
theorem same_index (A : Module.End ℚ V) (b c : Basis I ℚ V) :
    (toMatrix b b A).charpoly = (toMatrix c c A).charpoly := by
  apply similar (P := toMatrix c b LinearMap.id) (R := toMatrix b c LinearMap.id)
  · rw [← toMatrix_comp,← toMatrix_comp,LinearMap.comp_id,LinearMap.id_comp]
  · rw [← toMatrix_comp,LinearMap.comp_id,toMatrix_id]

omit [FiniteDimensional ℚ V] in
theorem change_index (A : Module.End ℚ V) (b : Basis I ℚ V) (e : I ≃ J) :
    toMatrix (b.reindex e) (b.reindex e) A = Matrix.reindex e e (toMatrix b b A) := by
  ext i j
  simp [toMatrix_apply]

theorem matrix (A : Module.End ℚ V) (b : Basis I ℚ V) :
    (toMatrix b b A).charpoly = chi A := by
  let c := Module.finBasis ℚ V
  let e := b.indexEquiv c
  rw [← charpoly_reindex e,← change_index]
  exact same_index A _ c

theorem intertwine (A : Module.End ℚ V) (B : Module.End ℚ W) (e : V ≃ₗ[ℚ] W)
    (h : ∀ x, e (A x) = B (e x)) : chi A = chi B := by
  let b := Module.finBasis ℚ V
  rw [← matrix A b,← matrix B (b.map e)]
  congr 1
  ext i j
  simp [toMatrix_apply,← h]

end Factors

end
end WSA
