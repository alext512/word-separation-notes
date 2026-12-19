import Ratio.Inversion

/-! The exact real hypothesis in §5 implies the dyadic input.
This does not require the estimate at any particular small degree. -/
namespace WordSeparation.Ratio
open ReversalCore DFA.Revision Real

def IdentityEstimate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
    log (hS n) ≤ C * log n ^ 3 / log (log n)

theorem gain_bound {r : ℕ} (hr : 4 ≤ r) :
    (gain r:ℝ) ≤ 12 * log (log ((2^r:ℕ):ℝ)) := by
  have high : 16 ≤ (2:ℕ)^r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have ll := loglog_lower high
  have u : (2:ℝ)^(Nat.log 2 (r+1)) ≤ (r:ℝ)+1 := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : r+1 ≠ 0)
  have v := log_le_log (by positivity) u
  rw [log_pow] at v
  have t : (r:ℝ)+1 ≤ 4 * log ((2^r:ℕ):ℝ) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
    have w : (4:ℝ) ≤ r := by exact_mod_cast hr
    linarith [mul_le_mul_of_nonneg_left two_low (Nat.cast_nonneg (α:=ℝ) r)]
  have w := log_le_log (by positivity) t
  rw [show (4:ℝ) = 2^2 by norm_num,
    log_mul (by norm_num) (by linarith),log_pow] at w
  norm_num at w
  rw [gain,Nat.cast_add,Nat.cast_one]
  push_cast at ll t ⊢
  rw [log_pow] at ll ⊢
  linarith [two_high,mul_le_mul_of_nonneg_left two_low
    (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (r+1)))]

theorem short_of_real (h : IdentityEstimate) : Short hS := by
  obtain ⟨C,pos,N,cap⟩ := h
  obtain ⟨A,bound⟩ := exists_nat_gt (24*C+1)
  refine ⟨A,N+4,?_⟩
  intro r hr
  let n : ℕ := 2^r
  have hi : N ≤ n := le_trans (by omega : N ≤ r) Nat.lt_two_pow_self.le
  have big : 16 ≤ n := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ r)
  have p := (hS_bounds n).1
  have u := lg_upper' p
  have l := gain_bound (by omega : 4 ≤ r)
  change (gain r:ℝ) ≤ 12 * log (log n) at l
  have ll := loglog_lower big
  have est := (le_div_iff₀ (by linarith : 0 < log (log n))).mp (cap n hi)
  have t := mul_le_mul_of_nonneg_left l (log_nonneg (by exact_mod_cast p : (1:ℝ) ≤ hS n))
  have v : (gain r:ℝ) ≤ ((r:ℝ)+1)^3 := by
    have e : (gain r:ℝ) ≤ (r:ℝ)+1 := by exact_mod_cast gain_le r
    exact e.trans (le_self_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) r]) (by decide))
  have w : log n ≤ (r:ℝ)+1 := by
    unfold n
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
    linarith [mul_le_mul_of_nonneg_left two_high (Nat.cast_nonneg (α:=ℝ) r)]
  have s := pow_le_pow_left₀ (log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) w 3
  refine ⟨lg (hS n),lg_ge _,?_⟩
  have res : (lg (hS n):ℝ) * gain r ≤ (A:ℝ) * ((r:ℝ)+1)^3 := by
    have z := mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) (gain r))
    linarith [mul_le_mul_of_nonneg_left s pos.le,
      mul_le_mul_of_nonneg_right bound.le (by positivity : 0 ≤ ((r:ℝ)+1)^3)]
  exact_mod_cast res

theorem strong_of_estimate (h : IdentityEstimate) : Strong :=
  strong_of_short (short_of_real h)

end WordSeparation.Ratio
