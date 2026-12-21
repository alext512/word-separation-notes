import WSA.Mean.Positive

/-! Principal determinants and all adjugate entries, including at a singular endpoint. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Mean

open Matrix
variable {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
  {M : Matrix Q Q ℚ}

structure Certificate (M : Matrix Q Q ℚ) : Prop where
  lower : 0 ≤ (1-M).det
  upper : (1-M).det ≤ 1
  nonneg : ∀ i j, 0 ≤ (1-M).adjugate i j
  paths : ∀ i j, (1-M).adjugate i j ≤ ∑ k ∈ range (Fintype.card Q), (M^k) i j

theorem Good.next (h : Good M) (i : Q) (j : Rest i) (k : ℕ) :
    ∑ a : Rest i, M i a.val * ((remove M i)^k) a j ≤ (M^(k+1)) i j.val := by
  rw [pow_succ',Matrix.mul_apply]
  refine le_trans ?_ (inject_sum (e := @Subtype.val Q (· ≠ i)) Subtype.val_injective
    (f := fun b => M i b * (M^k) b j.val)
    (fun b => mul_nonneg (h.nn _ _) (power_nonneg h.nn _ _ _)))
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (power_sub h.nn Subtype.val Subtype.val_injective _ a j) (h.nn i a.val)

theorem adj_bounds (h : Good M) (i j : Q) (e : Certificate (remove M i)) :
    0 ≤ (1-M).adjugate i j ∧
    (1-M).adjugate i j ≤ ∑ k ∈ range (Fintype.card Q), (M^k) i j := by
  rw [← remove_card i,sum_range_succ']
  by_cases a : j = i
  · subst j
    rw [adj_diag,remove_sub,pow_zero,Matrix.one_apply_eq]
    exact ⟨e.lower,e.upper.trans (le_add_of_nonneg_left (sum_nonneg
      fun _ _ => power_nonneg h.nn _ _ _))⟩
  let x : Rest i := ⟨j,a⟩
  rw [show (1-M).adjugate i j = _ from adj_step M i x,pow_zero,Matrix.one_apply_ne (Ne.symm a),
    add_zero]
  refine ⟨sum_nonneg (fun k _ => mul_nonneg (h.nn _ _) (e.nonneg k x)),?_⟩
  refine le_trans (sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left
    (e.paths k x) (h.nn i k.val))) ?_
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun k _ => h.next i x k

theorem certify_aux (n : ℕ) (size : Fintype.card Q = n) (h : Good M) : Certificate M := by
  induction n generalizing Q with
  | zero =>
    have t : IsEmpty Q := Fintype.card_eq_zero_iff.mp size
    have d := Matrix.det_eq_one_of_card_eq_zero (A := 1-M) size
    exact ⟨zero_le_one.trans d.ge,d.le,fun i => isEmptyElim i,fun i => isEmptyElim i⟩
  | succ n ih =>
    have s (i : Q) : Certificate (remove M i) :=
      ih (Nat.succ.inj ((remove_card i).trans size)) (h.del i)
    have a (i j : Q) := adj_bounds h i j (s i)
    have v (i j : Q) := (a i j).1
    have ne := Fintype.card_pos_iff.mp (show 0 < Fintype.card Q by omega)
    obtain ⟨i⟩ := ne
    letI : Nonempty Q := ⟨i⟩
    refine ⟨det_nonneg_of_adj h v,(det_le_diag h v i).trans ?_,v,fun i j => (a i j).2⟩
    rw [adj_diag,remove_sub]
    exact (s i).upper

theorem Good.cert (h : Good M) : Certificate M := certify_aux _ rfl h

theorem Good.principal (h : Good M) (e : R → Q) (u : Function.Injective e) :
    0 ≤ ((1-M).submatrix e e).det ∧ ((1-M).submatrix e e).det ≤ 1 := by
  have t := (h.sub e u).cert
  have g : (1-M).submatrix e e = 1-M.submatrix e e := by
    ext x y
    simp [Matrix.one_apply,u.eq_iff]
  rw [g]
  exact ⟨t.lower,t.upper⟩

theorem Good.adjugate (h : Good M) (i j : Q) :
    0 ≤ (1-M).adjugate i j ∧ (1-M).adjugate i j ≤ Fintype.card Q := by
  refine ⟨h.cert.nonneg _ _,(h.cert.paths _ _).trans ?_⟩
  simpa using sum_le_sum (s := range (Fintype.card Q)) (fun k _ => h.bound k i j)

end Mean

end
end WSA
