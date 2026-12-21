import Reference.Natural.Square
import Reference.Comparison

/-! The exact Xu–Regan v1 comparison as an independent route from permutations to functions. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section
namespace Natural

open Real Filter

theorem ratio {q : ℕ} (h : 2 ≤ q) :
    0 ≤ log (hT q) - log (hS q) ∧ log (hT q) - log (hS q) ≤ 5440 * log q ^ 2 := by
  obtain ⟨le,k⟩ := References.comparison_v1 h
  have s : (0:ℝ) < hS q := by exact_mod_cast hS_pos q
  refine ⟨sub_nonneg.mpr (Real.log_le_log s (by exact_mod_cast le)),?_⟩
  have l := Real.log_le_log (show (0:ℝ) < hT q by exact_mod_cast hT_pos q)
    (show (hT q : ℝ) ≤ (q:ℝ)^(544*(Nat.clog 2 q+1)+2) * hS q by exact_mod_cast k)
  rw [Real.log_mul (by positivity) s.ne',Real.log_pow] at l
  push_cast at l
  have u := Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast (by omega : 1 ≤ q))
  have g : 544*((Nat.clog 2 q : ℝ)+1)+2 ≤ 5440*log q := by linarith [(ceiling_bounds h).1]
  linarith [mul_le_mul_of_nonneg_right g u]

theorem via_comparison : DeterministicEstimate := by
  obtain ⟨C,c,h⟩ := permutation
  refine ⟨C+5440*10^5,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 2,log_nat_top.eventually (eventually_ge_atTop 1)]
    with q a b g
  have r : 1 ≤ log q := g
  have u := (pow_le_pow_right₀ r (show 2 ≤ 5 by decide)).trans (fifth_log r)
  linarith [(ratio b).2]

end Natural
end
end WSA
