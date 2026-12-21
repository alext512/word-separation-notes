import WSA.Mean.Denominator
import WSA.Moment.Descent

/-! Orbit average J, the mean matrix JB and the denominator of every minor, including cofactors. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Mean

open Matrix Function Cycles ReversalCore Rotation
variable {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
    {T : Tab Q} {P : Perm Q} {q t : ℕ}

def wordMatrix (T : Tab Q) (w : Word) : Matrix Q Q ℚ :=
  Matrix.of fun i j => (val T w i j : ℚ)

def J (P : Perm Q) : Matrix Q Q ℚ :=
  Matrix.of fun i j => if j ∈ orbit P i then (minimalPeriod P i : ℚ)⁻¹ else 0

def step (T : Tab Q) (P : Perm Q) : Matrix Q Q ℚ :=
  J P * wordMatrix T [true]

omit [DecidableEq Q] in
theorem word_apply (T : Tab Q) (w : Word) (x : Col Q) : wordMatrix T w *ᵥ x = act T w x := rfl

omit [DecidableEq Q] in
theorem word_cat (T : Tab Q) (u v : Word) : wordMatrix T (u++v) = wordMatrix T u * wordMatrix T v := by
  ext i j
  simp [wordMatrix,val_append,Matrix.mul_apply]

omit [DecidableEq Q] in
theorem J_apply (P : Perm Q) (x : Col Q) (i : Q) :
    (J P *ᵥ x) i = (∑ a ∈ range (minimalPeriod P i), x (P^[a] i)) / (minimalPeriod P i : ℚ) := by
  have h : ∑ j ∈ points P i, x j = ∑ a ∈ range (minimalPeriod P i), x (P^[a] i) := by
    symm
    apply sum_bij (fun a _ => P^[a] i)
    · exact fun a _ => Cycles.mem.mpr ⟨a,rfl⟩
    · exact fun a ma b mb h =>
        (iterate_eq_iterate_iff_of_lt_minimalPeriod (mem_range.mp ma) (mem_range.mp mb)).mp h
    · intro j m
      obtain ⟨a,l,e⟩ := orbit_short (Cycles.mem.mp m)
      exact ⟨a,mem_range.mpr l,e⟩
    · exact fun _ _ => rfl
  rw [← h,div_eq_inv_mul,points,mul_sum,Finset.sum_filter]
  simp [Matrix.mulVec,dotProduct,J,ite_mul]

omit [DecidableEq Q] in
theorem action (s : Spins T P) (size : Fintype.card Q ≤ q) (x : Col Q) :
    step T P *ᵥ x = driftMean T q x := by
  funext i
  rw [step,← mulVec_mulVec,J_apply,word_apply,s.mean size]

omit [DecidableEq Q] in
theorem rows {i j : Q} (h : leader P i = leader P j) : step T P i = step T P j := by
  have e := (leader_iff P j i).mp h
  funext k
  simp only [step,Matrix.mul_apply,J,Matrix.of_apply,period_eq e,orbit_eq e]

omit [DecidableEq Q] in
theorem row_fixed (T : Tab Q) (P : Perm Q) (x : Col Q) : Fixed P (step T P *ᵥ x) := by
  intro i
  change dotProduct (step T P (P i)) x = _
  rw [rows (leader_next P i)]
  rfl

omit [DecidableEq Q] in
theorem clear_entry (T : Tab Q) (P : Perm Q) (i j : Q) :
    Whole ((minimalPeriod P (leader P i) : ℚ) * step T P i j) := by
  rw [period_eq (leader_mem P i)]
  have w : step T P i j = (J P *ᵥ (wordMatrix T [true])ᵀ j) i := rfl
  rw [w,J_apply,mul_div_cancel₀ _ (by exact_mod_cast (period_pos P i).ne')]
  simp only [wordMatrix,Matrix.transpose_apply,Matrix.of_apply,← Nat.cast_sum]
  exact Whole.nat _

theorem clear (T : Tab Q) (P : Perm Q) (i j : Q) :
    Whole ((minimalPeriod P (leader P i) : ℚ) * (1-step T P) i j) := by
  rw [Matrix.sub_apply,mul_sub]
  apply Whole.sub _ (clear_entry _ _ _ _)
  apply (Whole.nat _).mul
  rw [Matrix.one_apply]
  split
  · exact Whole.one
  · exact Whole.zero

theorem congruent (T : Tab Q) (P : Perm Q) (i j k : Q) (e : leader P i = leader P j) :
    Whole ((1-step T P) i k - (1-step T P) j k) := by
  rw [Matrix.sub_apply,Matrix.sub_apply,rows e,sub_sub_sub_cancel_right]
  apply Whole.sub <;> rw [Matrix.one_apply] <;> split <;> first | exact Whole.one | exact Whole.zero

omit [DecidableEq Q] in
theorem in_reps (P : Perm Q) (i : Q) : leader P i ∈ reps P := mem_reps.mpr (leader_id _ _)

theorem clear_minor (T : Tab Q) (P : Perm Q) (u v : R → Q) :
    Whole ((denominator P : ℚ) * ((1-step T P).submatrix u v).det) := by
  refine whole_groups (reps P) (minimalPeriod P) (fun i => leader P (u i)) univ
    (fun _ => in_reps _ _) (by simp) (fun _ _ _ => clear _ _ _ _) ?_
  exact fun _ _ _ _ e _ => congruent _ _ _ _ _ e

theorem minor_den (T : Tab Q) (P : Perm Q) (u v : R → Q) :
    ((1-step T P).submatrix u v).det.den ∣ denominator P :=
  (clear_minor T P u v).den_dvd

theorem clear_det (T : Tab Q) (P : Perm Q) :
    Whole ((denominator P : ℚ) * (1-step T P).det) :=
  clear_minor T P id id

theorem clear_adj (T : Tab Q) (P : Perm Q) (a b : Q) :
    Whole ((denominator P : ℚ) * (1-step T P).adjugate a b) := by
  rw [Matrix.adjugate_apply]
  refine whole_groups (reps P) (minimalPeriod P) (leader P) (univ.erase b)
    (in_reps P) ?_ ?_ ?_
  · intro i h j
    have e : i=b := by simpa using h
    rw [e,Matrix.updateRow_self,Pi.single_apply]
    split <;> first | exact Whole.one | exact Whole.zero
  · intro i m j
    rw [Matrix.updateRow_ne (mem_erase.mp m).1]
    exact clear _ _ _ _
  · intro i m j n e k
    rw [Matrix.updateRow_ne (mem_erase.mp m).1,Matrix.updateRow_ne (mem_erase.mp n).1]
    exact congruent _ _ _ _ _ e

end Mean

end
end WSA
