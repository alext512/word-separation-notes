import WSA.Variation.IdentityBound
import WSA.Inverse

/-! Inversion at every large length. The deterministic size estimate is an explicit premise. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

open Filter Topology Real

/-- Only this weaker deterministic bound is required to deduce the square logarithm. -/
def DeterministicEstimate :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop, log (hT q) ≤ C * sqrtScale q

def lowerIndex (A : ℝ) (L : ℕ) :=
  ⌊(log L)^2/(2*A^2*log (log L))⌋₊

variable {A : ℝ} {q L : ℕ}

theorem lowerIndex_top (pos : 1 ≤ A) : Tendsto (lowerIndex A) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [log_nat_top.eventually (eventually_ge_atTop (2*A^2*b+1)),
    loglog_nat_top.eventually (eventually_ge_atTop 1)] with L l h
  have g : 2*A^2*b+1 ≤ log L := l
  have a : 1 ≤ log (log L) := h
  have s : 0 < log L := by linarith [show 0 ≤ 2*A^2*b by positivity]
  have z : log (log L) ≤ log L := by linarith [Real.log_le_sub_one_of_pos s]
  apply Nat.le_floor
  have ap : 0 < A := by linarith
  have tpos : 0 < log (log L) := by linarith
  rw [le_div_iff₀ (by positivity)]
  have t := mul_le_mul_of_nonneg_right g (le_trans (by norm_num : (0:ℝ) ≤ 1) a)
  nlinarith [mul_le_mul_of_nonneg_left z s.le]

theorem lowerIndex_length (pos : 1 ≤ A) (l : 1 ≤ log L) (h : 1 ≤ log (log L))
    (large : 2 ≤ lowerIndex A L) : Real.exp (A * sqrtScale (lowerIndex A L)) ≤ L := by
  let n := lowerIndex A L
  have p : 0 < log L := by linarith
  have lp : 0 < (L:ℝ) := by
    by_contra! e
    have r : (L:ℝ) = 0 := le_antisymm e (Nat.cast_nonneg _)
    simp [r] at p
  have np : 0 < (n:ℝ) := by
    exact_mod_cast (show 0 < n from lt_of_lt_of_le (by decide : 0 < (2:ℕ)) large)
  have ap : 0 < A := by linarith
  have den : 1 ≤ 2*A^2*log (log L) :=
    one_le_mul_of_one_le_of_one_le (by nlinarith) h
  have r : (n:ℝ) ≤ (log L)^2/(2*A^2*log (log L)) :=
    Nat.floor_le (div_nonneg (sq_nonneg _) (by linarith))
  have g : (n:ℝ) ≤ (log L)^2 := r.trans (div_le_self (sq_nonneg _) den)
  have k := Real.log_le_log np g
  rw [Real.log_pow] at k
  norm_num at k
  have e := (le_div_iff₀ (show 0 < 2*A^2*log (log L) by linarith)).mp r
  have t : 0 ≤ log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by
    change 2 ≤ n at large; omega))
  have s : (A * sqrtScale n)^2 ≤ (log L)^2 := by
    rw [mul_pow,sqrtScale,Real.sq_sqrt (mul_nonneg np.le t)]
    nlinarith [mul_le_mul_of_nonneg_left k (show 0 ≤ A^2*n by positivity)]
  apply (Real.le_log_iff_exp_le lp).mp
  change A * sqrtScale n ≤ log L
  nlinarith

theorem BoundThrough.pad {H : ℝ} (h : BoundThrough q H) (l : H ≤ L) :
    ∃ x y, PairAt L x y ∧ PolyEq q x y ∧ q < min (p x y) (p y x) := by
  obtain ⟨x,y,a,d,b,g⟩ := h
  have k := a.padAt d (show x.length ≤ L by exact_mod_cast b.trans l)
  exact ⟨_,_,k,g.pad a L,(g.pad a L).lt_min k.diff⟩

theorem deterministic_transfer (h : DeterministicEstimate) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ q : ℕ in atTop, BoundThrough q (Real.exp (A * sqrtScale q)) := by
  obtain ⟨C,c,h⟩ := h
  refine ⟨C+184,by linarith,?_⟩
  filter_upwards [identity_bound,h] with q r b
  obtain ⟨x,y,a,d,k,g⟩ := r
  refine ⟨x,y,a,d,k.trans ?_,g⟩
  rw [add_mul,Real.exp_add]
  exact mul_le_mul_of_nonneg_right ((Real.log_le_iff_le_exp
    (by exact_mod_cast hT_pos q)).mp b) (Real.exp_pos _).le

theorem square_lower_of_estimate (h : DeterministicEstimate) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ L ≥ N, ∃ v u,
      PairAt L v u ∧ c*(log L)^2/log (log L) ≤ (min (p v u) (p u v) : ℝ) := by
  obtain ⟨A,a,b⟩ := deterministic_transfer h
  have ap : 0 < A := by linarith
  refine ⟨1/(2*A^2),by positivity,eventually_atTop.1 ?_⟩
  filter_upwards [log_nat_top.eventually (eventually_ge_atTop 1),
    loglog_nat_top.eventually (eventually_ge_atTop 1),
    (lowerIndex_top a).eventually (eventually_ge_atTop 2),
    (lowerIndex_top a).eventually b] with L l g n m
  obtain ⟨x,y,pair,_,k⟩ := m.pad (lowerIndex_length a l g n)
  refine ⟨x,y,pair,?_⟩
  have r : lowerIndex A L + 1 ≤ min (p x y) (p y x) := k
  rw [div_mul_eq_mul_div,one_mul,← div_mul_eq_div_div]
  exact (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast r)

end
end WSA
