import WSA.Mean.Discount

/-! Positivity by continuity, cofactor deletion and the endpoint limit. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Mean

open Matrix Real Topology Filter
variable {Q : Type} [Fintype Q] [DecidableEq Q] {M : Matrix Q Q ℚ} {z : ℝ}

theorem continuous_green (M : Matrix Q Q ℚ) : Continuous (fun z : ℝ => (1-damp M z).det) :=
  (continuous_const.sub (continuous_id.smul continuous_const)).matrix_det

theorem Good.det_pos (h : Good M) (hz : 0 ≤ z) (u : z < 1) : 0 < (1-damp M z).det := by
  by_contra! e
  have b : 0 ≤ (1-damp M 0).det := by simp [damp]
  obtain ⟨y,mem,g⟩ := intermediate_value_Icc' hz (continuous_green M).continuousOn
    (show (0:ℝ) ∈ Set.Icc (1-damp M z).det (1-damp M 0).det from ⟨e,b⟩)
  exact (h.resolvent mem.1 (mem.2.trans_lt u)).1 g

theorem real_diagonal (M : Matrix Q Q ℚ) (z : ℝ) (i : Q) :
    (1-damp M z).adjugate i i = (1-damp (remove M i) z).det := by
  let A := (1-damp M z).updateRow i (Pi.single i (1:ℝ))
  have row (j : Q) : A i j = if j=i then 1 else 0 := by simp [A,Pi.single_apply]
  let p := fun j => j = i
  have u : A.toBlock p (fun j => ¬p j) = 0 := by
    ext j k
    change A j.val k.val = 0
    rw [show j.val = i from j.property,row,if_neg k.property]
  letI : Fintype {j : Q // p j} := Subtype.fintype p
  have v : (A.toBlock p p).det = 1 := by
    rw [Matrix.det_eq_elem_of_card_eq_one (by simp [p]) (⟨i,rfl⟩ : {j // p j})]
    change A i i = 1
    rw [row,if_pos rfl]
  rw [Matrix.adjugate_apply,Matrix.det_toBlock A p,u,Matrix.det_fromBlocks_zero₁₂,v,one_mul]
  congr 1
  ext j k
  change (1-damp M z).updateRow i _ j.val k.val = _
  rw [Matrix.updateRow_apply,if_neg j.property]
  simp [Matrix.one_apply,damp,liftMatrix,remove,Subtype.ext_iff]

theorem Good.delete_le (h : Good M) (hz : 0 ≤ z) (u : z < 1) (i : Q) :
    (1-damp M z).det ≤ (1-damp (remove M i) z).det := by
  have a := h.inverse_diag hz u i
  rw [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv,← div_eq_inv_mul,
    real_diagonal,le_div_iff₀ (h.det_pos hz u),one_mul] at a
  exact a

theorem Good.above_aux (n : ℕ) (size : Fintype.card Q ≤ n) (h : Good M)
    (hz : 0 ≤ z) (u : z < 1) : (1-damp M z).det ≤ 1 := by
  induction n generalizing Q with
  | zero =>
    haveI : IsEmpty Q := Fintype.card_eq_zero_iff.mp (by omega)
    rw [Matrix.det_isEmpty]
  | succ n ih =>
    cases isEmpty_or_nonempty Q with
    | inl e => rw [Matrix.det_isEmpty]
    | inr e =>
      obtain ⟨i⟩ := e
      exact (h.delete_le hz u i).trans
        (ih (by have := remove_card i; omega) (h.del i))

theorem Good.interval (h : Good M) (hz : 0 ≤ z) (u : z ≤ 1) :
    (1-damp M z).det ∈ Set.Icc (0:ℝ) 1 := by
  have l : Set.Ico (0:ℝ) 1 ⊆ (fun z : ℝ => (1-damp M z).det) ⁻¹' Set.Icc (0:ℝ) 1 :=
    fun x e => ⟨(h.det_pos e.1 e.2).le,h.above_aux _ le_rfl e.1 e.2⟩
  have a := closure_minimal l (isClosed_Icc.preimage (continuous_green M))
  rw [closure_Ico (by norm_num : (0:ℝ) ≠ 1)] at a
  exact a (show z ∈ Set.Icc (0:ℝ) 1 from ⟨hz,u⟩)

theorem Good.limit (h : Good M) : 0 ≤ (1-M).det ∧ (1-M).det ≤ 1 := by
  have k := h.interval (z := 1) zero_le_one le_rfl
  have e : 1 - damp M 1 = liftMatrix ℝ (1-M) := by
    rw [damp,one_smul,liftMatrix,liftMatrix,map_sub,map_one]
  rw [e,lift_det,Set.mem_Icc] at k
  exact_mod_cast k

end Mean

end
end WSA
