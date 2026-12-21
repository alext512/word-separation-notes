import WSA.Mean.Resolvent
import WSA.Variation.Survival

/-! Equivalence of singularity to path completeness and exact V1 inverse estimates. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Mean

open Matrix Function Cycles ReversalCore Rotation
variable {Q : Type} [Fintype Q] [DecidableEq Q] {T : Tab Q} {P : Perm Q}
    {M : Matrix Q Q ℚ} {q t n : ℕ} {x : Col Q} {i : Q}

theorem det_ne_of_kernel (h : ∀ x : Col Q, M *ᵥ x = 0 → x = 0) : M.det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro x y g
  exact sub_eq_zero.mp (h (x-y) (by rw [mulVec_sub,g,sub_self]))

omit [DecidableEq Q] in
theorem complete_of_positive (s : Spins T P) (e : EU T) (inv : step T P *ᵥ x = x)
    (pos : 0 < x i) : CompletePaths T := by
  have p := row_fixed T P x
  rw [inv] at p
  have l : x ≤ driftMean T (Fintype.card Q) x := by rw [← action s le_rfl,inv]
  obtain ⟨w,b⟩ := max_row e x i
  have t := b []
  rw [act_nil,Module.End.one_apply] at t
  apply Survives.complete (w := w) (x := i)
  intro v
  apply act_live (x := x)
  rw [max_propagate s p l b rfl]
  exact pos.trans_le t

theorem nonsingular (s : Spins T P) (e : EU T) (kill : ¬ CompletePaths T) :
    (1-step T P).det ≠ 0 := by
  apply det_ne_of_kernel
  intro x h
  rw [sub_mulVec,one_mulVec,sub_eq_zero] at h
  funext i
  change x i = 0
  rcases lt_trichotomy (x i) 0 with g|g|g
  · have u : step T P *ᵥ (-x) = -x := by rw [mulVec_neg,h.symm]
    exact (kill (complete_of_positive s e u (neg_pos.mpr g))).elim
  · exact g
  · exact (kill (complete_of_positive s e h.symm g)).elim

omit [DecidableEq Q] in
theorem live_complete (c : CompletePaths T) (w : Word) : live T w = 1 :=
  if_pos (c w)

theorem mass_complete (s : Spins T P) (c : CompletePaths T) (k : ℕ) :
    1 ≤ mass (step T P ^ k) := by
  let D := (sample (Fintype.card Q)).map turn
  have g : mix T D = step T P := mix_sample s le_rfl
  have a := live_bound T (trials D k)
  simp only [mix_power,g,show live T = fun _ => 1 from funext (live_complete c),
    Draw.avg_const] at a
  exact a

theorem singular (s : Spins T P) (e : EU T) (c : CompletePaths T) :
    (1-step T P).det = 0 := by
  by_contra h
  obtain ⟨k,g⟩ := exists_nat_gt ((Fintype.card Q:ℚ)^3 * denominator P)
  have f := (sum_le_sum (s := range k) (fun j _ => mass_complete s c j)).trans
    (mass_bound s e h k)
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at f
  exact not_lt_of_ge f g

theorem complete_iff (s : Spins T P) (e : EU T) :
    CompletePaths T ↔ (1-step T P).det = 0 :=
  ⟨singular s e,fun h => Classical.byContradiction fun n => nonsingular s e n h⟩

theorem incomplete_estimates (s : Spins T P) (e : EU T) (kill : ¬ CompletePaths T)
    (cy : PrimeCycles P t) (size : Fintype.card Q ≤ q) (qp : 0 < q) :
    1/(q:ℚ)^t ≤ (1-step T P).det ∧
    (∀ i j, 0 ≤ (1-step T P)⁻¹ i j ∧ (1-step T P)⁻¹ i j ≤ Fintype.card Q * (q:ℚ)^t) ∧
    ∀ n : ℕ, (∑ k ∈ range n, mass (step T P ^ k)) ≤ (Fintype.card Q:ℚ)^3 * (q:ℚ)^t := by
  have a := nonsingular s e kill
  have l : (denominator P : ℚ) ≤ (q:ℚ)^t := by exact_mod_cast denominator_le cy size qp
  refine ⟨(div_le_iff₀ (by positivity)).mpr ?_,fun i j => ⟨(mean_good s e).inv_nn i j,?_⟩,
    fun n => (mass_bound s e a n).trans (mul_le_mul_of_nonneg_left l (by positivity))⟩
  · rw [mul_comm]
    exact (det_lower s e a).trans (mul_le_mul_of_nonneg_right l (mean_good s e).cert.lower)
  · exact (inverse_le s e a i j).trans (mul_le_mul_of_nonneg_left l (by positivity))

end Mean

end
end WSA
