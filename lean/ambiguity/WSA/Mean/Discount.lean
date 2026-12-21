import WSA.Mean.Extension
import Mathlib.Topology.Instances.Matrix

/-! The real geometric series after discounting the matrix of means. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Mean

open Matrix Real Topology Filter
variable {Q : Type} [Fintype Q] [DecidableEq Q] {M : Matrix Q Q ℚ} {z : ℝ}

def damp (M : Matrix Q Q ℚ) (z : ℝ) := z • liftMatrix ℝ M

theorem damp_pow (M : Matrix Q Q ℚ) (z : ℝ) (n : ℕ) (i j : Q) :
    (damp M z ^ n) i j = z ^ n * ((M ^ n) i j : ℝ) := by
  rw [damp,smul_pow,liftMatrix,← map_pow,Matrix.smul_apply,smul_eq_mul]
  rfl

theorem Good.damp_bound (h : Good M) (hz : 0 ≤ z) (n : ℕ) (i j : Q) :
    0 ≤ (damp M z ^ n) i j ∧ (damp M z ^ n) i j ≤ z ^ n := by
  rw [damp_pow]
  exact ⟨mul_nonneg (by positivity) (by exact_mod_cast power_nonneg h.nn n i j),
    mul_le_of_le_one_right (by positivity) (by exact_mod_cast h.bound n i j)⟩

theorem Good.entry_summable (h : Good M) (hz : 0 ≤ z) (u : z < 1) (i j : Q) :
    Summable (fun n : ℕ => (damp M z ^ n) i j) := by
  exact Summable.of_nonneg_of_le (fun n => (h.damp_bound hz n i j).1)
    (fun n => (h.damp_bound hz n i j).2) (summable_geometric_of_lt_one hz u)

theorem Good.damp_summable (h : Good M) (hz : 0 ≤ z) (u : z < 1) :
    Summable (fun n : ℕ => damp M z ^ n) := by
  apply Pi.summable.mpr
  intro i
  exact Pi.summable.mpr (h.entry_summable hz u i)

theorem geometric_inverse (A : Matrix Q Q ℝ) (h : Summable (fun n : ℕ => A ^ n)) :
    (1-A) * (∑' n : ℕ, A ^ n) = 1 := by
  have t := h.tsum_eq_zero_add
  rw [sub_mul,one_mul,← h.tsum_mul_left]
  simp_rw [← pow_succ']
  simp only [pow_zero] at t
  exact sub_eq_of_eq_add t

theorem Good.resolvent (h : Good M) (hz : 0 ≤ z) (u : z < 1) :
    (1-damp M z).det ≠ 0 ∧ HasSum (fun n : ℕ => damp M z ^ n) (1-damp M z)⁻¹ := by
  have g := h.damp_summable hz u
  have k := geometric_inverse _ g
  refine ⟨?_,?_⟩
  · have e := congrArg Matrix.det k
    rw [det_mul,det_one] at e
    exact left_ne_zero_of_mul (e.trans_ne one_ne_zero)
  · rw [Matrix.inv_eq_right_inv k]
    exact g.hasSum

theorem Good.inverse_diag (h : Good M) (hz : 0 ≤ z) (u : z < 1) (i : Q) :
    1 ≤ (1-damp M z)⁻¹ i i := by
  have s := (h.resolvent hz u).2
  have l := Pi.hasSum.mp (Pi.hasSum.mp s i) i
  have a := l.summable.le_tsum 0 (fun n _ => (h.damp_bound hz n i i).1)
  simpa only [pow_zero,Matrix.one_apply_eq,l.tsum_eq] using a

end Mean

end
end WSA
