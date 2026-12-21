import WSA.Variation.Max

/-! Sign and uniqueness at the normalized coordinate of the weight equations. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {Q : Type} [Fintype Q] {T : Tab Q} {f : Equiv.Perm Q} {x : Col Q}
  {i : Q} {q : ℕ} {c : ℚ}

structure Equation (T : Tab Q) (f : Equiv.Perm Q) (q : ℕ) (x : Col Q) (c : ℚ) : Prop where
  fixed : Fixed f x
  mean : ∀ i, driftMean T q x i + c = x i

theorem Equation.neg (h : Equation T f q x c) : Equation T f q (-x) (-c) := by
  refine ⟨fun i => congrArg Neg.neg (h.fixed i),fun i => ?_⟩
  rw [drift_neg,Pi.neg_apply,Pi.neg_apply,← neg_add,h.mean]

theorem Equation.negative_drift (h : Equation T f q x c) (s : Spins T f)
    (e : EU T) (st : Strong T) (hc : c ≤ 0) (p : 0 < x i) :
    c = 0 ∧ ∀ j, 0 < x j := by
  let y (j : Q) := max (x j) 0
  have ypos : 0 ≤ y := fun _ => le_max_right _ _
  have yfix : Fixed f y := by intro j; unfold y; rw [h.fixed j]
  have ymono : ∀ j, driftMean T q x j ≤ driftMean T q y j :=
    drift_mono T q (show x ≤ y from fun j => le_max_left _ _)
  have ys : y ≤ driftMean T q y := by
    intro j
    refine max_le ?_ (drift_nonneg T q ypos j)
    exact le_trans (by linarith [h.mean j] : x j ≤ driftMean T q x j) (ymono j)
  have a : 0 < y i := lt_max_of_lt_left p
  have at_i := congrFun (subinvariant_eq s e st yfix ys a) i
  have b : y i = x i := max_eq_left p.le
  refine ⟨by linarith [h.mean i,ymono i],fun j => ?_⟩
  have r := subinvariant_positive s e st yfix ys ypos a j
  exact (lt_max_iff.mp r).resolve_right (lt_irrefl _)

theorem Equation.positive_drift (h : Equation T f q x c) (s : Spins T f)
    (e : EU T) (st : Strong T) (hc : 0 < c) (i : Q) : 0 < x i := by
  have nn : 0 ≤ x := by
    intro j
    by_contra! p
    have r := h.neg.negative_drift s e st (neg_nonpos.mpr hc.le)
      (i := j) (neg_pos.mpr p)
    exact hc.ne (neg_eq_zero.mp r.1).symm
  have t : 0 ≤ driftMean T q x i := drift_nonneg T q nn i
  linarith [h.mean i]

theorem Equation.zero (h : Equation T f q x c) (s : Spins T f)
    (e : EU T) (st : Strong T) (p : x i = 0) : c = 0 ∧ x = 0 := by
  have z : c = 0 := by
    rcases lt_trichotomy c 0 with l|l|l
    · have r := h.neg.positive_drift s e st (neg_pos.mpr l) i
      simp [p] at r
    · exact l
    · exact False.elim ((h.positive_drift s e st l i).ne p.symm)
  refine ⟨z,funext fun j => ?_⟩
  change x j = 0
  rcases lt_trichotomy (x j) 0 with l|l|l
  · have r := h.neg.negative_drift s e st (neg_nonpos.mpr z.ge) (i := j) (neg_pos.mpr l)
    have t := r.2 i
    simp [p] at t
  · exact l
  · exact False.elim (((h.negative_drift s e st z.le l).2 i).ne p.symm)

theorem Equation.sign (h : Equation T f q x c) (s : Spins T f)
    (e : EU T) (st : Strong T) (p : 0 < x i) : 0 ≤ c ∧ ∀ j, 0 < x j := by
  rcases le_or_gt c 0 with g|g
  · obtain ⟨z,r⟩ := h.negative_drift s e st g p
    exact ⟨z.ge,r⟩
  · exact ⟨g.le,h.positive_drift s e st g⟩

end
end WSA
