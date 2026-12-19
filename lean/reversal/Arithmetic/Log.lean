import Ratio.Elementary
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Bounds in natural logarithms for the integer parameters. -/
namespace WordSeparation.Ratio
open ReversalCore WordSeparation.Returns Real

theorem two_low : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [log_inv] at h
  linarith

theorem two_high : log 2 ≤ 1 := by
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem two_pos : 0 < log 2 := log_pos (by norm_num)

variable {n : ℕ}

theorem log_lower (hn : 2 ≤ n) : 1/2 ≤ log (n:ℝ) :=
  two_low.trans (log_le_log (by norm_num) (by exact_mod_cast hn))

theorem loglog_lower (hn : 16 ≤ n) : 1/2 ≤ log (log (n:ℝ)) := by
  have l : (2:ℝ)^4 ≤ n := by norm_num; exact_mod_cast hn
  have t := log_le_log (by norm_num : (0:ℝ) < 2^4) l
  rw [log_pow] at t
  norm_num at t
  exact two_low.trans (log_le_log (by norm_num) (by linarith [two_low]))

theorem lg_upper (hn : 0 < n) :
    (lg n:ℝ) ≤ log n / log 2 + 1 := by
  have k : (2:ℝ)^(lg n) ≤ 2*n := by exact_mod_cast lg_close hn
  have h := log_le_log (by positivity) k
  rw [log_pow,log_mul (by norm_num) (by positivity)] at h
  rw [← sub_le_iff_le_add,le_div_iff₀ two_pos]
  linarith

theorem lg_upper' (hn : 0 < n) : (lg n:ℝ) ≤ 2*log n + 1 := by
  apply (lg_upper hn).trans
  apply add_le_add <;> try exact le_rfl
  rw [div_le_iff₀ two_pos]
  have h := log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)
  nlinarith [mul_le_mul_of_nonneg_left two_low h]

theorem lg_coarse (hn : 2 ≤ n) : (lg n:ℝ) ≤ 4*log n := by
  linarith [lg_upper' (by omega : 0 < n),log_lower hn]

theorem lg_cost {d : ℕ} (hn : 2 ≤ n) (h : n < 2^d) :
    log n / log 2 < (d:ℝ) := by
  have b : (n:ℝ) < (2:ℝ)^d := by exact_mod_cast h
  have p := Real.log_lt_log (by exact_mod_cast (by omega : 0 < n)) b
  rw [Real.log_pow] at p
  exact (div_lt_iff₀ two_pos).mpr p

theorem states_coarse (hn : 2 ≤ n) : (states n:ℝ) ≤ 62*log n := by
  have s : (states n:ℝ) ≤ 6*(lg n:ℝ)+19 := by exact_mod_cast coarse_states hn
  linarith [log_lower hn,lg_coarse hn]

theorem states_fine (hn : 16 ≤ n) :
    (states n:ℝ) ≤ 2*log n / log 2 + 74*log (log n) := by
  have h : 2 ≤ n := by omega
  have pos : 0 < lg n := by
    have := lg_ge n
    by_contra e
    rw [show lg n = 0 by omega,pow_zero] at this
    omega
  have s : (states n:ℝ) ≤ 2*(lg n:ℝ) + 2*(lg (lg n):ℝ) + 23 := by
    exact_mod_cast state_bound h
  have t := log_le_log (by positivity) (lg_coarse h)
  rw [show (4:ℝ) = 2^2 by norm_num,log_mul (by norm_num)
    (ne_of_gt (by linarith [log_lower h])), log_pow] at t
  norm_num at t
  rw [mul_div_assoc]
  linarith [lg_upper (by omega : 0 < n),lg_upper' pos,loglog_lower hn,two_high]

theorem real_overhead (hn : 2 ≤ n) :
    (multiplier n:ℝ) ≤ exp (601000*(log n)^2) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  unfold multiplier
  rw [Nat.cast_pow,← Real.log_le_iff_le_exp (by positivity),log_pow]
  push_cast
  have ll := log_lower hn
  have q : 149040*(lg n:ℝ)+2263 ≤ 601000*log n := by linarith [lg_coarse hn]
  rw [pow_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_right q (by linarith)

end WordSeparation.Ratio
