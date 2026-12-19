import Gap.Balance
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Natural logarithms and real fractional powers, at every length. -/
namespace WordSeparation.Gap
open Real
noncomputable section

def sizeLog (n : ℕ) := log (2*(n:ℝ)+2)

theorem low_two : 1/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [log_inv] at h
  linarith

theorem sizeLog_pos (n : ℕ) : 0 < sizeLog n :=
  log_pos (by linarith [(Nat.cast_nonneg (α:=ℝ) n)])

theorem depth_log (n : ℕ) : (depth n:ℝ) ≤ 4 * sizeLog n := by
  have k : (2:ℝ)^depth n ≤ 2*(2*(n:ℝ)+2) := by
    have d := depth_low n
    have p := depth_pos n
    have b : 2^depth n ≤ 2*(2*n+2) := by
      conv_lhs => rw [← Nat.sub_add_cancel p,pow_succ]
      rw [Nat.mul_comm _ 2]
      exact Nat.mul_le_mul_left 2 (show 2^(depth n-1) ≤ 2*n+2 by omega)
    exact_mod_cast b
  have a := log_le_log (by positivity) k
  rw [log_pow,log_mul (by norm_num) (by positivity)] at a
  have b : log 2 ≤ sizeLog n := log_le_log (by norm_num) (by linarith [(Nat.cast_nonneg (α:=ℝ) n)])
  unfold sizeLog at *
  nlinarith [mul_le_mul_of_nonneg_left low_two (Nat.cast_nonneg (α:=ℝ) (depth n))]

def rate (n : ℕ) := (n:ℝ)^(1/4:ℝ) * sizeLog n^(19/4:ℝ)

theorem fourth (n : ℕ) : rate n ^ 4 = (n:ℝ) * sizeLog n ^ 19 := by
  rw [rate,mul_pow,← rpow_mul_natCast (Nat.cast_nonneg n),
    ← rpow_mul_natCast (sizeLog_pos n).le]
  rw [show (1/4:ℝ)*(↑(4:ℕ))=1 by norm_num,rpow_one,
    show (19/4:ℝ)*(↑(4:ℕ))=↑(19:ℕ) by norm_num,rpow_natCast]

theorem real_fourth (n : ℕ) :
    (states n:ℝ)^4 ≤ (68292771840 * rate n)^4 := by
  have i : (states n:ℝ)^4 ≤ 66692160^4 * n * (depth n:ℝ)^19 := by
    exact_mod_cast integer n
  have a := pow_le_pow_left₀ (Nat.cast_nonneg _) (depth_log n) 19
  apply i.trans
  apply (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (66692160:ℝ)^4*n)).trans
  rw [mul_pow (68292771840:ℝ),fourth]
  have p := sizeLog_pos n
  calc
    _ = (66692160^4 * 4^19) * (n * sizeLog n ^ 19) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem quantitative (n : ℕ) : (states n:ℝ) ≤ 68292771840 * rate n := by
  have p := sizeLog_pos n
  have z : 0 ≤ rate n := by unfold rate; positivity
  apply (rpow_le_rpow_iff (Nat.cast_nonneg _) (by positivity)
    (by norm_num : (0:ℝ) < ↑(4:ℕ))).mp
  rw [rpow_natCast,rpow_natCast]
  exact real_fourth n

end
end WordSeparation.Gap
