import WSA.Laws.Recurrence
import WSA.Deterministic.XuRegan

/-! Choose integer budgets at the square-root scale and quantify contraction at half the degree. -/
namespace WSA
open ReversalCore Equiv Finset
open scoped Classical
noncomputable section

namespace Laws

open Real Filter
variable {n : ℕ}

theorem log_cube (r : ℕ) (large : 1000 ≤ log n) (bits : (r:ℝ) + 3 ≤ 10*log n) :
    1000*(r+1)^3 ≤ 2000000 * threshold n := by
  have big : 1 ≤ log n := by linarith
  have sq : 1000000 ≤ (log n)^2 := by nlinarith
  have n0 : 0 ≤ log n := by linarith
  have a : ((1000*(r+1)^3 : ℕ) : ℝ) ≤ ((2000000 * threshold n : ℕ) : ℝ) := by
    push_cast
    calc
      _ ≤ 1000*(10*log n)^3 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ (log n)^5 := by nlinarith only [mul_le_mul_of_nonneg_right sq (pow_nonneg n0 3)]
      _ ≤ 10^5 * sqrtScale n := fifth_log big
      _ ≤ _ := by
        have h : sqrtScale n ≤ (threshold n : ℝ) := Nat.le_ceil _
        linarith [Nat.cast_nonneg (α := ℝ) (threshold n)]
  exact_mod_cast a

theorem log_square (r : ℕ) (large : 1 ≤ log n) (bits : (r:ℝ) + 3 ≤ 10*log n) :
    n*r ≤ (2000000 * threshold n)^2 := by
  have q := Nat.cast_nonneg (α := ℝ) n
  have z : 0 ≤ log n := by linarith
  have a : n*log n = (sqrtScale n)^2 := (Real.sq_sqrt (mul_nonneg q z)).symm
  have h : sqrtScale n ≤ (threshold n : ℝ) := Nat.le_ceil _
  have s : 0 ≤ sqrtScale n := Real.sqrt_nonneg _
  have k := pow_le_pow_left₀ s h 2
  have p := mul_le_mul_of_nonneg_left (show (r:ℝ) ≤ 10*log n by linarith) q
  have v : ((n*r:ℕ) : ℝ) ≤ (((2000000 * threshold n)^2 : ℕ) : ℝ) := by
    push_cast
    nlinarith only [p,k,a,sq_nonneg (threshold n : ℝ)]
  exact_mod_cast v

theorem make_budget (hi : 12 ≤ n) (large : 1000 ≤ log n) :
    ∃ r b, Diameter.Budget n r b ∧ (b:ℝ) ≤ 4000000*sqrtScale n := by
  have t : 2 ≤ n := by omega
  have g : 1 ≤ log n := by linarith
  obtain ⟨z,_,b,u,_⟩ := scale_estimates t g
  have p : 1 ≤ threshold n := by exact_mod_cast (z.trans (Nat.le_ceil _))
  have s : Nat.sqrt n ≤ threshold n := by
    have d := Nat.sqrt_le' n
    nlinarith
  have l := (ceiling_bounds t).1
  refine ⟨Nat.clog 2 n,2000000 * threshold n,
    ⟨by omega,Nat.clog_pos (by decide : 1<2) t,Nat.le_pow_clog (by decide) _,
      log_square _ g l,log_cube _ large l,by omega,by omega⟩,?_⟩
  push_cast
  linarith

theorem half_scale (hi : 12 ≤ n) (large : 1 ≤ log n) :
    4 * sqrtScale (n/2) ≤ 3 * sqrtScale n := by
  let m := n / 2
  have M : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by unfold m; omega)
  have D : (m:ℝ)*2 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 2
  have p : 0 ≤ (m:ℝ) := by positivity
  have n0 : 0 ≤ log n := by linarith
  have v : log m ≤ log n := Real.log_le_log (by linarith) (by linarith)
  have a : (sqrtScale m)^2 = m*log m := Real.sq_sqrt (mul_nonneg p (Real.log_nonneg M))
  have c : (sqrtScale n)^2 = n*log n := Real.sq_sqrt (by positivity)
  have s : 2*(sqrtScale m)^2 ≤ (sqrtScale n)^2 := by
    rw [a,c]
    linarith only [mul_le_mul_of_nonneg_left v p,mul_le_mul_of_nonneg_right D n0]
  have z : 0 ≤ sqrtScale n := Real.sqrt_nonneg _
  change 4*sqrtScale m ≤ _
  nlinarith

end Laws

end
end WSA
