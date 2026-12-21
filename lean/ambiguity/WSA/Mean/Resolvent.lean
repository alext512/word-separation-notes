import WSA.Mean.Mixture

/-! The Green matrix and its bounded finite sums in the nonsingular case. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Mean

open Matrix Function Cycles ReversalCore Rotation
variable {Q : Type} [Fintype Q] [DecidableEq Q] {T : Tab Q} {P : Perm Q}
    {M : Matrix Q Q ℚ} {q t n : ℕ}

theorem inv_entry (M : Matrix Q Q ℚ) (i j : Q) :
    M⁻¹ i j = M.adjugate i j / M.det := by
  rw [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv,div_eq_inv_mul]

theorem Good.inv_nn (h : Good M) (i j : Q) : 0 ≤ (1-M)⁻¹ i j := by
  rw [inv_entry]
  exact div_nonneg (h.cert.nonneg i j) h.cert.lower

theorem finite_series (a : (1-M).det ≠ 0) (n : ℕ) (i j : Q) :
    (∑ k ∈ range n, (M^k) i j) + (M^n * (1-M)⁻¹) i j = (1-M)⁻¹ i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have t : M^n * (1-M) * (1-M)⁻¹ = M^n :=
      Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr a)
    rw [mul_sub,mul_one,← pow_succ,sub_mul] at t
    have e := congrArg (fun A : Matrix Q Q ℚ => A i j) t
    simp only [Matrix.sub_apply] at e
    rw [sum_range_succ]
    linarith

theorem Good.series_le (h : Good M) (a : (1-M).det ≠ 0) (n : ℕ) (i j : Q) :
    ∑ k ∈ range n, (M^k) i j ≤ (1-M)⁻¹ i j :=
  (le_add_of_nonneg_right (multiply_nonneg (power_nonneg h.nn n) h.inv_nn i j)).trans_eq
    (finite_series a n i j)

theorem det_lower (s : Spins T P) (e : EU T) (a : (1-step T P).det ≠ 0) :
    1 ≤ (denominator P : ℚ)*(1-step T P).det :=
  (clear_det T P).lower (mul_pos (by exact_mod_cast denominator_pos P)
    (lt_of_le_of_ne (mean_good s e).cert.lower a.symm))

theorem inverse_le (s : Spins T P) (e : EU T) (a : (1-step T P).det ≠ 0) (i j : Q) :
    (1-step T P)⁻¹ i j ≤ Fintype.card Q * (denominator P : ℚ) := by
  have g := mean_good s e
  rw [inv_entry,div_le_iff₀ (lt_of_le_of_ne g.cert.lower a.symm),mul_assoc]
  exact (g.adjugate i j).2.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (det_lower s e a))

theorem mass_bound (s : Spins T P) (e : EU T) (a : (1-step T P).det ≠ 0) (n : ℕ) :
    ∑ k ∈ range n, mass (step T P ^ k) ≤ (Fintype.card Q:ℚ)^3 * denominator P := by
  unfold mass
  rw [sum_comm]
  calc
    _ ≤ ∑ _i : Q, ∑ _j : Q, Fintype.card Q * (denominator P : ℚ) := by
      apply sum_le_sum
      intro i _
      rw [sum_comm]
      exact sum_le_sum fun j _ =>
        ((mean_good s e).series_le a n i j).trans (inverse_le s e a i j)
    _ = _ := by simp; ring

end Mean

end
end WSA
