import Reference.Natural.Seed
import WSA.Laws.LogBudget

/-! The deterministic estimate needed for V1, and the unconditional polynomial ambiguity lower bound. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section
namespace Natural

open Laws Real Filter

theorem finite_step {n r b : ℕ} (h : Diameter.Budget n r b) (hi : 12 ≤ n) :
    hS n ≤ 2^(5000057*b) * hS (n/2) := by
  obtain ⟨C,c,t⟩ := seed h hi
  exact recurrence h c t

theorem log_step {n : ℕ} (hi : 12 ≤ n) (large : 1000 ≤ log n) :
    log (hS n) ≤ 21000000000000 * sqrtScale n + log (hS (n/2)) := by
  obtain ⟨r,b,u,v⟩ := make_budget hi large
  have B : (hS n : ℝ) ≤ (2:ℝ)^(5000057*b) * hS (n/2) := by
    exact_mod_cast finite_step u hi
  have P : 0 < (hS (n/2) : ℝ) := by exact_mod_cast hS_pos (n/2)
  have e := Real.log_le_log (by exact_mod_cast hS_pos n) B
  rw [Real.log_mul (by positivity) P.ne',Real.log_pow] at e
  have m : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  push_cast at e
  have z : 0 ≤ sqrtScale n := Real.sqrt_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α := ℝ) b)]

theorem log_global {N : ℕ} (h : ∀ n ≥ N, 12 ≤ n ∧ 1000 ≤ log n) (n : ℕ) :
    log (hS n) ≤ 84000000000000 * sqrtScale n + log (hS N) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases v : n ≤ N
    · obtain ⟨D,s,e⟩ := shortest_code N
      have g : D.Universal n := fun Q _ l => s Q (l.trans v)
      have k := (D.shortest g).trans_eq e
      have u := Real.log_le_log (by exact_mod_cast hS_pos n)
        (show (hS n : ℝ) ≤ hS N by exact_mod_cast k)
      have z : 0 ≤ sqrtScale n := Real.sqrt_nonneg _
      linarith
    obtain ⟨hi,a⟩ := h n (by omega)
    have t := log_step hi a
    have q := half_scale hi (by linarith)
    have m := ih (n/2) (by omega)
    linarith

theorem permutation : PermutationEstimate := by
  obtain ⟨N,h⟩ := eventually_atTop.1
    ((eventually_ge_atTop (12:ℕ)).and (log_nat_top.eventually (eventually_ge_atTop 1000)))
  have P : 0 ≤ log (hS N) := Real.log_nonneg (by exact_mod_cast hS_pos N)
  refine ⟨84000000000000 + log (hS N),by linarith,?_⟩
  filter_upwards [eventually_ge_atTop N] with n v
  obtain ⟨a,b⟩ := h n v
  have u : 1000 ≤ log n := b
  have z := (scale_estimates (show 2 ≤ n by omega) (by linarith)).1
  have q := log_global h n
  linarith [le_mul_of_one_le_right P z]

theorem deterministic : DeterministicEstimate := estimate_iff.mpr permutation

end Natural

open Real

/-- V1 Theorem 1, for each sufficiently large integer length, in both directions. -/
theorem square_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ L ≥ N, ∃ v u,
      PairAt L v u ∧ c*(log L)^2/log (log L) ≤ (min (p v u) (p u v) : ℝ) :=
  square_lower_of_estimate Natural.deterministic

end
end WSA
