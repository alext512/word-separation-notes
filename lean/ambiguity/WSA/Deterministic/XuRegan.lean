import WSA.Deterministic.Transfer

/-! The quantitative asymptotic premise of Xu and Regan v1, exposed at the permutation minimum. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

open Filter Topology Real

/-- The order bound in the permutation part of Theorem 1.2 in arXiv:2612.21244v1. -/
def XuReganUpper :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop,
    log (hS q) ≤ C * (log q)^4 * log (log q)

theorem fifth_log {q : ℕ} (a : 1 ≤ log q) : (log q)^5 ≤ 10^5 * sqrtScale q := by
  have p : 0 < (q:ℝ) := by
    by_contra! h
    have z := le_antisymm h (Nat.cast_nonneg q)
    rw [z,Real.log_zero] at a
    norm_num at a
  have l : 0 ≤ log q := by linarith
  have r : log q / 10 ≤ Real.exp (log q / 10) := by
    linarith [Real.add_one_le_exp (log q/10)]
  have g : (log q / 10)^10 ≤ q := by
    refine (pow_le_pow_left₀ (by linarith : 0 ≤ log q / 10) r 10).trans_eq ?_
    rw [← Real.exp_nat_mul]
    norm_num
    rw [show 10 * (log q / 10) = log q by ring,Real.exp_log p]
  have b : (log q/10)^5 ≤ sqrtScale q := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact g.trans (le_mul_of_one_le_right p.le a)
  rw [div_pow,div_le_iff₀ (by norm_num)] at b
  rw [mul_comm]
  exact b

theorem XuReganUpper.permutation (h : XuReganUpper) : PermutationEstimate := by
  obtain ⟨C,c,h⟩ := h
  refine ⟨C*10^5,by positivity,?_⟩
  filter_upwards [h,log_nat_top.eventually (eventually_ge_atTop 1)] with q b a
  have g : 1 ≤ log q := a
  have l : log (log q) ≤ log q := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < log q)]
  calc
    _ ≤ C * (log q)^4 * log (log q) := b
    _ ≤ C * (log q)^4 * log q := mul_le_mul_of_nonneg_left l (by positivity)
    _ = C * (log q)^5 := by ring
    _ ≤ C * (10^5 * sqrtScale q) := mul_le_mul_of_nonneg_left (fifth_log g) c.le
    _ = _ := by ring

theorem square_lower_of_xu_regan (h : XuReganUpper) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ L ≥ N, ∃ v u,
      PairAt L v u ∧ c*(log L)^2/log (log L) ≤ (min (p v u) (p u v) : ℝ) :=
  square_lower_of_perm h.permutation

end
end WSA
