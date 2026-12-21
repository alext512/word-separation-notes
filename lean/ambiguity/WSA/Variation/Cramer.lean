import WSA.Variation.Heights
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.Perm

/-! A bounded integral ray from the permutation formula and Cramer's rule. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {D : ℕ}

theorem Small.det (A : Matrix I I ℚ) (h : ∀ i j, Small D (A i j)) :
    Small ((Fintype.card I).factorial * D^(Fintype.card I)) A.det := by
  rw [Matrix.det_apply',← Fintype.card_perm]
  apply Small.all
  intro σ
  have t : Small (D^(Fintype.card I)) (∏ i, A (σ i) i) :=
    Small.prod Finset.univ _ (fun i _ => h _ _)
  rcases Int.units_eq_one_or (Perm.sign σ) with z|z
  · simpa [z] using t
  · simpa [z] using t.neg

theorem integerRay (A : Op I) (ker : ∀ x, A x = 0 → x = 0)
    (bound : ∀ v, BoundedCol 1 v → BoundedCol D (A v)) (z : I) (pos : 1 ≤ D) :
    ∃ (x : Col I) (d : ℚ), 0 < d ∧ BoundedCol ((Fintype.card I).factorial *
      D^(Fintype.card I)) x ∧ A x = d • (Pi.single z 1 : Col I) := by
  let M := LinearMap.toMatrix' A
  let b : Col I := Pi.single z 1
  have mv (x : Col I) : M.mulVec x = A x := by
    rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
  have inj : Function.Injective M.mulVec := by
    intro x y g
    rw [mv,mv] at g
    exact sub_eq_zero.mp (ker (x-y) (by rw [map_sub,g,sub_self]))
  have nz : M.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp
    (Matrix.mulVec_injective_iff_isUnit.mp inj))
  have ok : A (M.cramer b) = M.det • b := by rw [← mv,Matrix.mulVec_cramer]
  have bd : BoundedCol ((Fintype.card I).factorial * D^(Fintype.card I)) (M.cramer b) := by
    intro i
    rw [Matrix.cramer_apply]
    apply Small.det
    intro j k
    rw [Matrix.updateCol_apply]
    split
    · simp only [b, Pi.single_apply]
      split
      · exact Small.one.mono pos
      · exact Small.zero _
    · rw [show M = LinearMap.toMatrix' A from rfl,LinearMap.toMatrix'_apply]
      apply bound
      intro a
      change Small 1 (if a=k then 1 else 0)
      split
      · exact Small.one
      · exact Small.zero _
  rcases lt_or_gt_of_ne nz with h|h
  · refine ⟨-M.cramer b,-M.det,neg_pos.mpr h,fun i => (bd i).neg,?_⟩
    rw [map_neg,ok,neg_smul]
  · exact ⟨M.cramer b,M.det,h,bd,ok⟩

end
end WSA
