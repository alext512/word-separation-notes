import WSA.Mean.Cofactor
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Elementary order arguments for rational matrices with every power bounded entrywise. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Mean

open Matrix
variable {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
  {M : Matrix Q Q ℚ} {x y : Q → ℚ}

structure Good (M : Matrix Q Q ℚ) : Prop where
  nn : ∀ i j, 0 ≤ M i j
  bound : ∀ (k : ℕ) i j, (M^k) i j ≤ 1

omit [Fintype Q] in
theorem one_nonneg (i j : Q) : 0 ≤ (1 : Matrix Q Q ℚ) i j := by
  rw [Matrix.one_apply]
  split <;> norm_num

omit [DecidableEq Q] in
theorem multiply_nonneg {A B : Matrix Q Q ℚ} (a : ∀ i j, 0 ≤ A i j) (b : ∀ i j, 0 ≤ B i j)
    (i j : Q) : 0 ≤ (A * B) i j :=
  Finset.sum_nonneg fun k _ => mul_nonneg (a i k) (b k j)

theorem power_nonneg (h : ∀ i j, 0 ≤ M i j) (k : ℕ) : ∀ i j, 0 ≤ (M^k) i j := by
  induction k with
  | zero => rw [pow_zero]; exact one_nonneg
  | succ k ih => rw [pow_succ]; exact multiply_nonneg ih h

omit [DecidableEq R] in
theorem inject_sum {e : R → Q} (u : Function.Injective e) {f : Q → ℚ}
    (h : ∀ i, 0 ≤ f i) : ∑ i, f (e i) ≤ ∑ j, f j := by
  rw [← sum_image (f := f) (s := univ) (g := e) u.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => h i)

theorem power_sub (h : ∀ i j, 0 ≤ M i j) (e : R → Q) (u : Function.Injective e)
    (k : ℕ) (i j : R) : ((M.submatrix e e)^k) i j ≤ (M^k) (e i) (e j) := by
  induction k generalizing i j with
  | zero => simp [Matrix.one_apply,u.eq_iff]
  | succ k ih =>
    rw [pow_succ',pow_succ',Matrix.mul_apply,Matrix.mul_apply]
    exact (sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (ih a j) (h (e i) (e a)))).trans
      (inject_sum (f := fun b => M (e i) b * (M^k) b (e j)) u
        (fun b => mul_nonneg (h _ _) (power_nonneg h _ _ _)))

theorem Good.sub (h : Good M) (e : R → Q) (u : Function.Injective e) : Good (M.submatrix e e) :=
  ⟨fun _ _ => h.nn _ _,fun k i j => (power_sub h.nn e u k i j).trans (h.bound _ _ _)⟩

theorem Good.del (h : Good M) (i : Q) : Good (remove M i) :=
  h.sub Subtype.val Subtype.val_injective

omit [DecidableEq Q] in
theorem vec_mono (h : ∀ i j, 0 ≤ M i j) (le : x ≤ y) : M *ᵥ x ≤ M *ᵥ y :=
  fun i => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le j) (h i j)

theorem Good.vec_upper (h : Good M) (k : ℕ) (a : ∀ i, 0 ≤ x i) (i : Q) :
    ((M^k) *ᵥ x) i ≤ ∑ j, x j :=
  sum_le_sum fun j _ => mul_le_of_le_one_left (a j) (h.bound k i j)

/-- No nonnegative vector can increase strictly at all coordinates under M. -/
theorem Good.no_growth [Nonempty Q] (h : Good M) (a : ∀ i, 0 ≤ x i)
    (b : ∀ i, x i < (M *ᵥ x) i) : False := by
  obtain ⟨i⟩ := (inferInstance : Nonempty Q)
  obtain ⟨z,_,m⟩ := exists_min_image (univ : Finset Q)
    (fun j => (M *ᵥ x) j - x j) univ_nonempty
  let d := (M *ᵥ x) z - x z
  let B := ∑ j, x j
  have large (j : Q) : x j ≤ B := single_le_sum (fun j _ => a j) (mem_univ j)
  have dp : 0 < d := sub_pos.mpr (b z)
  have Bp : 0 < B := by
    have t := h.vec_upper 1 a i
    rw [pow_one] at t
    exact (a i).trans_lt ((b i).trans_le t)
  let c := d/B
  have cp : 0 < c := div_pos dp Bp
  have gain (j : Q) : (1+c)*x j ≤ (M *ᵥ x) j := by
    have r : c*x j ≤ d := (mul_le_mul_of_nonneg_left (large j) cp.le).trans_eq
      (div_mul_cancel₀ _ Bp.ne')
    have t : d ≤ (M *ᵥ x) j - x j := m j (mem_univ j)
    linarith
  have growth (k : ℕ) (j : Q) : (1+(k:ℚ)*c)*x j ≤ ((M^k) *ᵥ x) j := by
    induction k generalizing j with
    | zero => simp
    | succ k ih =>
      have t := vec_mono h.nn
        (show (1+(k:ℚ)*c) • x ≤ (M^k) *ᵥ x from ih) j
      rw [mulVec_smul,Pi.smul_apply,smul_eq_mul,mulVec_mulVec] at t
      rw [pow_succ',Nat.cast_succ]
      refine le_trans ?_ t
      have u := mul_le_mul_of_nonneg_left (gain j) (show (0:ℚ) ≤ 1+k*c by positivity)
      nlinarith [show 0 ≤ (k:ℚ)*c^2*x j by exact mul_nonneg (by positivity) (a j)]
  have some : ∃ j, 0 < x j := by
    by_contra! e
    exact (not_le_of_gt Bp) (sum_nonpos (fun j _ => e j))
  obtain ⟨j,e⟩ := some
  obtain ⟨k,w⟩ := exists_nat_gt (B / (c*x j))
  have g : B < (k:ℚ) * (c*x j) := (div_lt_iff₀ (mul_pos cp e)).mp w
  have u : (1+(k:ℚ)*c)*x j ≤ B := (growth k j).trans (h.vec_upper k a j)
  nlinarith

theorem det_nonneg_of_adj [Nonempty Q] (h : Good M)
    (a : ∀ i j, 0 ≤ (1-M).adjugate i j) : 0 ≤ (1-M).det := by
  by_contra! hneg
  let A := (1-M).adjugate
  let u := fun _ : Q => (1:ℚ)
  have e : (1-M) *ᵥ (A *ᵥ u) = (1-M).det • u := by
    rw [mulVec_mulVec,show A = (1-M).adjugate from rfl,Matrix.mul_adjugate,
      smul_mulVec_assoc,one_mulVec]
  rw [sub_mulVec,one_mulVec] at e
  apply h.no_growth (x := A *ᵥ u)
  · intro i
    exact sum_nonneg (fun j _ => mul_nonneg (a i j) zero_le_one)
  · intro i
    have d := congrFun e i
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,show u i = 1 from rfl,mul_one] at d
    exact sub_neg.mp (d.trans_lt hneg)

theorem det_le_diag (h : Good M) (a : ∀ i j, 0 ≤ (1-M).adjugate i j) (i : Q) :
    (1-M).det ≤ (1-M).adjugate i i := by
  have t := congrArg (fun A : Matrix Q Q ℚ => A i i) (Matrix.mul_adjugate (1-M))
  rw [sub_mul,one_mul] at t
  change (1-M).adjugate i i - (M * (1-M).adjugate) i i = (1-M).det * (1 : Matrix Q Q ℚ) i i at t
  rw [Matrix.one_apply_eq,mul_one] at t
  exact t.symm.trans_le (sub_le_self _ (multiply_nonneg h.nn a i i))

end Mean

end
end WSA
