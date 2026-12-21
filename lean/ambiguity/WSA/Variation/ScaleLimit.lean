import WSA.Variation.Inversion

/-! The exact floor-sensitive square-root asymptotic in §9. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

open Filter Topology Real

namespace Length
variable {c : ℝ}

def index (c : ℝ) (L : ℕ) := c * (log L)^2 / log (log L)

theorem index_top (hc : 0 < c) : Tendsto (index c) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (log_nat_top.const_mul_atTop hc)
  filter_upwards [log_nat_top.eventually (eventually_gt_atTop 0),
    loglog_nat_top.eventually (eventually_gt_atTop 0)] with L a b
  have p : 0 < log L := a
  have t : 0 < log (log L) := b
  have d : log (log L) ≤ log L := by linarith [Real.log_le_sub_one_of_pos p]
  exact (le_div_iff₀ t).mpr (by
    nlinarith [mul_le_mul_of_nonneg_left d (show 0 ≤ c*log L by positivity)])

theorem log_div_limit : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
  have t : Tendsto (fun x : ℝ => √(4 / x)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (4:ℝ)) |>.div_atTop tendsto_id |>.sqrt)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x a
    exact div_nonneg (Real.log_nonneg a) (by linarith)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x a
    have p : 0 < x := by linarith
    have e : (log x / x)^2 ≤ 4 / x := by
      rw [div_pow,div_le_div_iff₀ (by positivity) p]
      nlinarith [mul_le_mul_of_nonneg_right (square_log a) p.le]
    exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (sqrt_le_sqrt e))

theorem log_limit (hc : 0 < c) :
    Tendsto (fun L : ℕ => log ⌊index c L⌋₊ / log (log L)) atTop (𝓝 2) := by
  have s := index_top hc
  have r : Tendsto (fun L : ℕ => (⌊index c L⌋₊ : ℝ)/index c L) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp s
  have low := (r.log one_ne_zero).div_atTop loglog_nat_top
  have den := log_div_limit.comp loglog_nat_top
  have const := (tendsto_const_nhds (x := log c)).div_atTop loglog_nat_top
  have t := (low.add const).add (tendsto_const_nhds (x := (2:ℝ))) |>.sub den
  rw [zero_add,zero_add,sub_zero] at t
  refine t.congr' ?_
  filter_upwards [log_nat_top.eventually (eventually_gt_atTop 0),
    loglog_nat_top.eventually (eventually_gt_atTop 0),
    (tendsto_nat_floor_atTop.comp s).eventually (eventually_gt_atTop 0)] with L a b n
  have p : 0 < log L := a
  have m : 0 < log (log L) := b
  have u : (0:ℝ) < ⌊index c L⌋₊ := by exact_mod_cast (show 0 < ⌊index c L⌋₊ from n)
  have w : 0 < index c L := by unfold index; positivity
  change log ((⌊index c L⌋₊ : ℝ) / index c L) / log (log L) + log c / log (log L) + 2 -
    log (log (log L)) / log (log L) = _
  rw [Real.log_div u.ne' w.ne']
  have eq : log (index c L) = log c + 2*log (log L) - log (log (log L)) := by
    unfold index
    rw [Real.log_div (by positivity) m.ne',Real.log_mul hc.ne' (by positivity),Real.log_pow]
    norm_num
  rw [eq]
  field_simp
  ring

theorem floor_limit (hc : 0 < c) :
    Tendsto (fun L : ℕ => sqrtScale ⌊c * (log L)^2 / log (log L)⌋₊ / log L)
      atTop (𝓝 √(2*c)) := by
  have s := index_top hc
  have r : Tendsto (fun L : ℕ => (⌊index c L⌋₊ : ℝ)/index c L) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp s
  have t := (((log_limit hc).mul (tendsto_const_nhds (x := c))).mul r).sqrt
  rw [mul_one] at t
  refine t.congr' ?_
  filter_upwards [log_nat_top.eventually (eventually_gt_atTop 0),
    loglog_nat_top.eventually (eventually_gt_atTop 0),
    (tendsto_nat_floor_atTop.comp s).eventually (eventually_ge_atTop 1)] with L a b k
  have p : 0 < log L := a
  have m : 0 < log (log L) := b
  let n := ⌊index c L⌋₊
  have u : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from k)
  have pos := mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg u)
  change √(log n / log (log L) * c * ((n:ℝ) / index c L)) =
    √((n:ℝ) * log n) / log L
  rw [show log n / log (log L) * c * ((n:ℝ) / index c L) =
      (n:ℝ) * log n / (log L)^2 by unfold index; field_simp; ring]
  rw [Real.sqrt_div pos,Real.sqrt_sq p.le]

end Length

end
end WSA
