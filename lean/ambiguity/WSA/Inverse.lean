import WSA.Gap
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The logarithmic unrestricted budget and the cheaper-direction ratio at every large length. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

open Filter Topology Real
variable {n L : ℕ}

theorem ceiling_bits (n : ℕ) : ⌈Real.logb 2 n⌉₊ = Nat.clog 2 n := by
  simpa using Real.natCeil_logb_natCast 2 n

theorem ceiling_bounds (h : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) + 3 ≤ 10 * log n ∧ 2^(Nat.clog 2 n+3) ≤ 16*n := by
  have t := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (x := n) h
  have p := Nat.clog_pos (by decide : 1 < 2) h
  have e : Nat.clog 2 n = (Nat.clog 2 n).pred+1 := (Nat.succ_pred_eq_of_pos p).symm
  constructor
  · have l := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    have a : (1:ℝ)/2 ≤ log 2 := by norm_num at l; linarith
    have b : log 2 ≤ log n := Real.log_le_log (by norm_num) (by exact_mod_cast h)
    have u := Real.log_lt_log (by positivity : 0 < (2:ℝ)^(Nat.clog 2 n).pred)
      (show (2:ℝ)^(Nat.clog 2 n).pred < (n:ℝ) by exact_mod_cast t)
    rw [Real.log_pow] at u
    rw [e,Nat.cast_add,Nat.cast_one]
    nlinarith [mul_le_mul_of_nonneg_left a
      (show (0:ℝ) ≤ ((Nat.clog 2 n).pred : ℝ) by positivity)]
  · rw [e,add_assoc,pow_add]
    rw [show (2:ℕ)^(1+3)=16 by decide]
    omega

theorem ceiling_exp (h : 2 ≤ n) :
    25 * ((Nat.clog 2 n + 3 : ℕ) : ℝ) * 2^(Nat.clog 2 n+3) ≤ 4000*n*log n := by
  obtain ⟨a,b⟩ := ceiling_bounds h
  calc
    _ ≤ 25 * (10*log n) * (16*n) := by
      apply mul_le_mul _ (by exact_mod_cast b) (by positivity)
      · have : 0 ≤ 10*log n := le_trans (by positivity) a
        exact mul_nonneg (by norm_num) this
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simpa using a
    _ = _ := by ring

theorem clog_top : Tendsto (fun n : ℕ => Nat.clog 2 n) atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [eventually_ge_atTop (2^m)] with n h
  simpa only [Nat.clog_pow 2 m (by decide)] using Nat.clog_mono_right 2 h

theorem inverse_budget :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℕ, Real.exp (4000*(n:ℝ)*log n) ≤ L →
      ∃ v u, PairAt L v u ∧ Shared (Nat.clog 2 n+3) v u ∧
        max (d v u) (d u v) ≤ Nat.clog 2 n+3 ∧ n < min (p v u) (p u v) := by
  have top (b : ℕ) : Tendsto (fun n : ℕ => Nat.clog 2 n + b) atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [clog_top.eventually (eventually_ge_atTop m)] with n h
    change m ≤ Nat.clog 2 n at h
    omega
  filter_upwards [eventually_ge_atTop 2,(top 3).eventually gap_explicit,
    (top 1).eventually enough_masks] with n hn g a
  intro L l
  obtain ⟨v,u,e,f,j,z⟩ := (g L ((Real.exp_le_exp.mpr (ceiling_exp hn)).trans l)).2
  have t : 2^(Nat.clog 2 n)+2 ≤ mCount (Nat.clog 2 n+1) := by simpa using a.2.2
  have x := Nat.le_pow_clog (by decide : 1<2) n
  rw [show Nat.clog 2 n+3-2=Nat.clog 2 n+1 by omega] at z
  exact ⟨v,u,e,f,j,by omega⟩

theorem logarithmic_budget :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ L : ℕ, Real.exp (K*n*log n) ≤ L →
      ∃ v u, PairAt L v u ∧ Shared (⌈Real.logb 2 n⌉₊+3) v u ∧
        max (d v u) (d u v) ≤ ⌈Real.logb 2 n⌉₊+3 ∧ n < min (p v u) (p u v) := by
  obtain ⟨N,t⟩ := eventually_atTop.1 inverse_budget
  refine ⟨4000,by norm_num,N,fun n h L l => ?_⟩
  rw [ceiling_bits]
  exact t n h L l

theorem log_nat_top : Tendsto (fun L : ℕ => log L) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem loglog_nat_top : Tendsto (fun L : ℕ => log (log L)) atTop atTop :=
  Real.tendsto_log_atTop.comp log_nat_top

theorem square_log {x : ℝ} (h : 1 ≤ x) : log x ^ 2 ≤ 4*x := by
  have t := Real.add_one_le_exp (log x/2)
  have a : 0 ≤ log x := Real.log_nonneg h
  have b : log x/2 ≤ Real.exp (log x/2) := by linarith
  have g := pow_le_pow_left₀ (by linarith : 0 ≤ log x/2) b 2
  rw [pow_two (Real.exp _),← Real.exp_add,add_halves,Real.exp_log (by linarith : 0 < x)] at g
  linarith

def target (L : ℕ) := ⌊log L / (4000 * log (log L))⌋₊

theorem target_top : Tendsto target atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [log_nat_top.eventually (eventually_ge_atTop 1),
    loglog_nat_top.eventually (eventually_ge_atTop (16000*(b:ℝ)+1))] with L u w
  have h : 1 ≤ log L := u
  have g : 16000*(b:ℝ)+1 ≤ log (log L) := w
  have p : 0 < log (log L) := by linarith [Nat.cast_nonneg (α := ℝ) b]
  apply Nat.le_floor
  rw [le_div_iff₀ (by positivity)]
  nlinarith [square_log h,mul_le_mul_of_nonneg_right g p.le]

theorem ratio_explicit :
    ∀ᶠ L : ℕ in atTop, ∃ v u, PairAt L v u ∧
      (1/40000:ℝ)*log L/(log (log L))^2 ≤
        (min (p v u) (p u v) : ℝ) / (min (d v u) (d u v) : ℝ) := by
  filter_upwards [eventually_ge_atTop 1,log_nat_top.eventually (eventually_ge_atTop 1),
    loglog_nat_top.eventually (eventually_ge_atTop 1),target_top.eventually (eventually_ge_atTop 2),
    target_top.eventually inverse_budget] with L l h g hn large
  let n := target L
  have a : 1 ≤ log L := h
  have b : 1 ≤ log (log L) := g
  have t : 2 ≤ n := hn
  have lp : 0 < log L := by linarith
  have r : 0 < log (log L) := by linarith
  have m : (n:ℝ) ≤ log L / (4000 * log (log L)) := Nat.floor_le (by positivity)
  have m' : (n:ℝ) ≤ log L :=
    m.trans (div_le_self lp.le (by linarith))
  have z : log n ≤ log (log L) := Real.log_le_log (by exact_mod_cast (by omega : 0<n)) m'
  have len : Real.exp (4000*(n:ℝ)*log n) ≤ L := by
    rw [← Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0<L))]
    have t' := (le_div_iff₀ (by positivity : 0 < 4000*log (log L))).mp m
    nlinarith [mul_le_mul_of_nonneg_left z (show 0 ≤ 4000*(n:ℝ) by positivity)]
  obtain ⟨v,u,e,_,budget,y⟩ := large L len
  have low : log L / (4000 * log (log L)) ≤ (min (p v u) (p u v) : ℝ) := by
    have t' : n+1 ≤ min (p v u) (p u v) := y
    have c := Nat.lt_floor_add_one (log L / (4000 * log (log L)))
    exact c.le.trans (show (n:ℝ)+1 ≤ _ by exact_mod_cast t')
  have high : (min (d v u) (d u v) : ℝ) ≤ 10 * log (log L) := by
    have j : min (d v u) (d u v) ≤ Nat.clog 2 n + 3 := min_le_max.trans budget
    exact (show (min (d v u) (d u v) : ℝ) ≤ (Nat.clog 2 n : ℝ)+3 by exact_mod_cast j).trans
      ((ceiling_bounds t).1.trans (by linarith))
  have hpos : (0:ℝ) < min (d v u : ℝ) (d u v : ℝ) := by
    exact_mod_cast lt_min (d_spec e.diff).positive (d_spec e.diff.symm).positive
  refine ⟨v,u,e,?_⟩
  calc
    _ = log L / (4000 * log (log L)) / (10 * log (log L)) := by
      field_simp
      all_goals first | ring1 | (ring_nf; simp)
    _ ≤ _ := div_le_div₀ (le_trans (by positivity) low) low hpos high

theorem cheaper_ratio :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ L ≥ N, ∃ v u, PairAt L v u ∧
      c*log L/(log (log L))^2 ≤ (min (p v u) (p u v) : ℝ) / (min (d v u) (d u v) : ℝ) :=
  ⟨1/40000,by norm_num,eventually_atTop.1 ratio_explicit⟩

end
end WSA
