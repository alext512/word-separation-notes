import Arithmetic.Log

/-! The precise real ceiling of the number of segments used in §2. -/
namespace WordSeparation.Ratio
open ReversalCore Real

noncomputable section

def rounds (n : ℕ) := ⌈2*(width n:ℝ)*(2*n+3)*log n⌉₊

variable {n k r : ℕ}

theorem exponential_test (hn : 2 ≤ n) (hk : 2 ≤ k)
    (bound : 2*(k:ℝ)*(2*n+3)*log n ≤ r) :
    Enough k r (n^(2*n+2)) := by
  let d : ℝ := 2*k
  have two : (2:ℝ) ≤ k := by exact_mod_cast hk
  have one : 1 < d := by unfold d; linarith
  have pos : 0 < d := by linarith
  have pl : 0 < d-1 := by linarith
  have t := log_le_sub_one_of_pos (div_pos pl pos)
  rw [log_div pl.ne' pos.ne'] at t
  have t' := mul_le_mul_of_nonneg_left t pos.le
  rw [mul_sub d ((d-1)/d),mul_div_cancel₀ _ pos.ne',mul_one] at t'
  have diff := mul_le_mul_of_nonneg_left t' (Nat.cast_nonneg (α:=ℝ) r)
  have pn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have lp : 0 < log n := by linarith [log_lower hn]
  have z : (n:ℝ)^(2*n+2) * (d-1)^r < d^r := by
    rw [← log_lt_log_iff (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
    apply lt_of_mul_lt_mul_left _ pos.le
    push_cast
    change d*(2*n+3)*log n ≤ r at bound
    linarith [mul_pos pos lp]
  have dcast : ((2*k-1:ℕ):ℝ) = d-1 := by
    rw [Nat.cast_sub (by omega)]
    unfold d
    push_cast
    rfl
  rw [← dcast,show d = ((2*k:ℕ):ℝ) by simp [d]] at z
  exact_mod_cast z

theorem rounds_enough (hn : 2 ≤ n) : Enough (width n) (rounds n) (n^(2*n+2)) :=
  exponential_test hn (by have := width_low hn; omega) (Nat.le_ceil _)

theorem log_two_finer : log 2 ≤ 5/6 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/2)
  have k := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/3)
  have e := log_mul (by norm_num : (3:ℝ)/2 ≠ 0) (by norm_num : (4:ℝ)/3 ≠ 0)
  rw [show (3:ℝ)/2*(4/3)=2 by norm_num] at e
  linarith

theorem rounds_le (hn : 2 ≤ n) : rounds n ≤ steps n := by
  apply Nat.ceil_le.mpr
  have t : log n ≤ (lg n:ℝ)*log 2 := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast lg_ge n)
  have p : (2:ℝ) ≤ n := by exact_mod_cast hn
  have c := mul_le_mul_of_nonneg_left log_two_finer (Nat.cast_nonneg (α:=ℝ) (lg n))
  have s := mul_le_mul_of_nonneg_left (t.trans c) (by positivity : 0 ≤ 2*(n:ℝ)+3)
  unfold steps
  push_cast
  rw [mul_assoc (2*(width n:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [mul_le_mul_of_nonneg_right p (Nat.cast_nonneg (α:=ℝ) (lg n)),
    Nat.cast_nonneg (α:=ℝ) (lg n)]

end
end WordSeparation.Ratio
