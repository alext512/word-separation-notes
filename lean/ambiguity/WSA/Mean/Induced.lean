import WSA.Mean.Spectrum
import WSA.Mean.Contract

/-! Every nonzero complex eigenvalue occurs on the smaller orbit space. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Mean

open Matrix Function ReversalCore Cycles
variable {Q : Type} [Fintype Q] [DecidableEq Q] {T : Tab Q} {P : Perm Q} {z : ℂ}
  {x : Q → ℂ}

def compressed (T : Tab Q) (P : Perm Q) : Matrix (reps P) (reps P) ℚ :=
  Matrix.of fun i j => contracted T P i.val j.val

theorem image_fixed (T : Tab Q) (P : Perm Q) (x : Q → ℂ) {i j : Q}
    (a : j ∈ orbit P i) :
    (liftMatrix ℂ (step T P) *ᵥ x) j = (liftMatrix ℂ (step T P) *ᵥ x) i := by
  change (∑ k, (step T P j k:ℂ) * x k) = ∑ k, (step T P i k:ℂ) * x k
  rw [rows (leader_eq a)]

theorem eigen_fixed (a : liftMatrix ℂ (step T P) *ᵥ x = z • x) (nz : z ≠ 0)
    {i j : Q} (m : j ∈ orbit P i) : x j = x i := by
  have t := image_fixed T P x m
  rw [a,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at t
  exact mul_left_cancel₀ nz t

theorem induced_complex (a : liftMatrix ℂ (step T P) *ᵥ x = z • x) (nz : z ≠ 0) :
    liftMatrix ℂ (compressed T P) *ᵥ (fun i => x i.val) = z • (fun i => x i.val) := by
  funext i
  have b := congrFun a i.val
  change (∑ j, (step T P i.val j:ℂ) * x j) = z * x i.val at b
  rw [← sum_fiberwise_of_maps_to (s := univ) (g := leader P) (t := reps P)
    (fun _ _ => in_reps _ _)] at b
  change (∑ j : reps P, (contracted T P i.val j.val:ℂ) * x j.val) = z * x i.val
  rw [← b]
  refine Eq.trans (Finset.sum_attach (reps P) (fun j => (contracted T P i.val j:ℂ) * x j)) ?_
  apply sum_congr rfl
  intro j m
  have h : univ.filter (fun b => leader P b = j) = points P j := by
    ext k
    simp only [mem_filter,mem_univ,true_and,Cycles.mem,← leader_iff,mem_reps.mp m]
  rw [h,← orbit_sum,Rat.cast_sum,sum_mul]
  exact sum_congr rfl fun b g => by rw [eigen_fixed a nz (Cycles.mem.mp g)]

theorem compressed_spectrum (nz : z ≠ 0) (t : z ∈ spectrum ℂ (liftMatrix ℂ (step T P))) :
    z ∈ spectrum ℂ (liftMatrix ℂ (compressed T P)) := by
  obtain ⟨x,nx,a⟩ := eig_iff.mp t
  refine eig_iff.mpr ⟨_,?_,induced_complex a nz⟩
  intro h
  apply nx
  funext i
  exact (eigen_fixed a nz (leader_mem P i)).symm.trans
    (congrFun h (⟨leader P i,in_reps P i⟩ : reps P))

end Mean

end
end WSA
