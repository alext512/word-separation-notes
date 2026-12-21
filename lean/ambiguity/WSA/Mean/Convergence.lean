import WSA.Mean.Decay
import WSA.Mean.Continuous

/-! Limit and nonsingularity by the auxiliary distribution, without using completeness criteria. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Mean

open Matrix ReversalCore Cycles Topology Filter
variable {Q : Type} [Fintype Q] [DecidableEq Q] {T : Tab Q} {P : Perm Q}

theorem order_limit (s : Spins T P) (e : EU T) (kill : ¬ CompletePaths T) :
    ∃ m, 0 < m ∧ Tendsto (fun k : ℕ => liftMatrix ℝ (step T P ^ (m*k))) atTop (𝓝 0) := by
  obtain ⟨m,l,r0,r1,h⟩ := byOrder_decay s e kill
  let r := (trials (byOrder P) m).avg (live T)
  have lim : Tendsto (fun k : ℕ => (r:ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by exact_mod_cast r0) (by exact_mod_cast r1)
  refine ⟨m,l,?_⟩
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  change Tendsto (fun k : ℕ => ((step T P ^ (m*k)) i j : ℝ)) atTop (𝓝 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim ?_ ?_
  · intro k
    change (0:ℝ) ≤ ((step T P ^ (m*k)) i j : ℝ)
    exact_mod_cast power_nonneg (mean_good s e).nn (m*k) i j
  · intro k
    have z := h (m*k) i j
    rw [Nat.mul_div_cancel_left _ l] at z
    change ((step T P ^ (m*k)) i j : ℝ) ≤ (r:ℝ) ^ k
    exact_mod_cast z

theorem order_det (s : Spins T P) (e : EU T) (kill : ¬ CompletePaths T) :
    (1-step T P).det ≠ 0 := by
  obtain ⟨m,_,h⟩ := order_limit s e kill
  have t := ((continuous_const.sub continuous_id).matrix_det :
    Continuous (fun x : Matrix Q Q ℝ => (1-x).det)).continuousAt.tendsto.comp h
  have v : Tendsto (fun k : ℕ => (1 - liftMatrix ℝ (step T P ^ (m*k))).det)
      atTop (𝓝 1) := by simpa only [Function.comp_def,id_eq,sub_zero,det_one] using t
  intro z
  have a (k : ℕ) : (1 - liftMatrix ℝ (step T P ^ (m*k))).det = 0 := by
    have b : 1 - liftMatrix ℝ (step T P ^ (m*k)) =
        liftMatrix ℝ (1 - step T P ^ (m*k)) := by
      rw [liftMatrix,liftMatrix,map_sub,map_one]
    rw [b,lift_det,← geom_sum_mul_neg,det_mul,z,mul_zero,Rat.cast_zero]
  simp_rw [a] at v
  exact one_ne_zero (tendsto_nhds_unique v tendsto_const_nhds)

theorem order_estimates (s : Spins T P) (e : EU T) (kill : ¬ CompletePaths T) :
    1 ≤ (denominator P : ℚ)*(1-step T P).det ∧
    ∀ i j, (1-step T P)⁻¹ i j ≤ Fintype.card Q * (denominator P : ℚ) := by
  have d := order_det s e kill
  have l := (mean_good s e).limit.1
  have a := (clear_det T P).lower (mul_pos (by exact_mod_cast denominator_pos P)
    (lt_of_le_of_ne l d.symm))
  exact ⟨a,inverse_le s e d⟩

end Mean

end
end WSA
