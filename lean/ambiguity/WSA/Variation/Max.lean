import WSA.Variation.Act

/-! A finite maximum principle for nonnegative subinvariant columns. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {Q : Type} [Fintype Q] {T : Tab Q} {f : Equiv.Perm Q} {x y : Col Q}
  {i j : Q} {q : ℕ} {u : Word} {c : ℚ}

theorem drift_mono (T : Tab Q) (q : ℕ) (h : x ≤ y) :
    driftMean T q x ≤ driftMean T q y := by
  intro i
  exact Draw.avg_mono _ (fun a _ => act_mono T (turn a) h i)

theorem drift_nonneg (T : Tab Q) (q : ℕ) (h : 0 ≤ x) : 0 ≤ driftMean T q x :=
  fun i => Draw.le_avg (fun a _ => act_nonneg T (turn a) h i)

theorem drift_neg (T : Tab Q) (q : ℕ) (x : Col Q) : driftMean T q (-x) = -driftMean T q x := by
  funext i
  simp only [driftMean,Draw.avg,map_neg,Pi.neg_apply,Finset.sum_neg_distrib,neg_div]

/-- At fixed input i all possible output rows are indexed by subsets of Q. -/
theorem max_row (e : EU T) (x : Col Q) (i : Q) :
    ∃ w, ∀ v, act T v x i ≤ act T w x i := by
  let row (w : Word) : Finset Q := Finset.univ.filter (Path T w i)
  let L : Finset (Finset Q) := Finset.univ.filter (fun S => ∃ w, row w = S)
  have m (w) : row w ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,rfl⟩
  have a (w) : act T w x i = ∑ j ∈ row w, x j := by
    simp [act_apply,e.indicator,row,Finset.sum_filter]
  obtain ⟨S,h,g⟩ := Finset.exists_max_image L (fun S => ∑ j ∈ S, x j)
    (show L.Nonempty from ⟨_,m []⟩)
  obtain ⟨w,rfl⟩ := (Finset.mem_filter.mp h).2
  exact ⟨w,fun v => by rw [a,a]; exact g _ (m v)⟩

theorem max_propagate (s : Spins T f) (p : Fixed f x) (h : x ≤ driftMean T q x)
    (bound : ∀ w, act T w x i ≤ c) (top : act T u x i = c) (v : Word) :
    act T (u++v) x i = c := by
  induction v generalizing u with
  | nil => simpa
  | cons b v ih =>
    rw [← List.singleton_append,← List.append_assoc]
    apply ih
    cases b
    · rw [act_cat,s.act,Module.End.mul_apply,show shiftOp f x = x from funext p]
      exact top
    · have a : c ≤ (Rotation.sample q).avg (fun a => act T (u++turn a) x i) := by
        rw [act_drift,← top]
        exact act_mono _ _ h _
      exact Draw.at_max (fun _ _ => bound _) a (Rotation.sample_zero q)

theorem act_live {i : Q} (h : 0 < act T u x i) : ∃ j, Path T u i j := by
  by_contra! e
  have z (j) : val T u i j = 0 := Nat.eq_zero_of_not_pos fun p => e j ((support _ _ _ _).mp p)
  simp [act_apply,z] at h

theorem max_drift (s : Spins T f) (p : Fixed f x) (h : x ≤ driftMean T q x)
    (bound : ∀ w, act T w x i ≤ c) (top : act T u x i = c) (e : Path T u i j) :
    driftMean T q x j = x j := by
  have g : act T u (driftMean T q x) i = c := by
    rw [← act_drift]
    apply le_antisymm (Draw.avg_le (fun _ _ => bound _))
    exact Draw.le_avg fun a _ => (max_propagate s p h bound top (turn a)).ge
  have z : 0 ≤ driftMean T q x - x := fun k => sub_nonneg.mpr (h k)
  have r := act_path z e
  simp only [map_sub,Pi.sub_apply,g,top,sub_self] at r
  exact le_antisymm (sub_nonpos.mp r) (h j)

/-- Equality follows from positivity somewhere and arbitrarily extending a maximizing row. -/
theorem subinvariant_eq (s : Spins T f) (e : EU T) (st : Strong T)
    (p : Fixed f x) (h : x ≤ driftMean T q x) (a : 0 < x i) :
    driftMean T q x = x := by
  obtain ⟨u,b⟩ := max_row e x i
  have t := b []
  rw [act_nil,Module.End.one_apply] at t
  obtain ⟨j,g⟩ := act_live (a.trans_le t)
  funext k
  obtain ⟨w,r⟩ := st j k
  exact max_drift s p h b (max_propagate s p h b rfl w) (path_join g r)

theorem subinvariant_positive (s : Spins T f) (e : EU T) (st : Strong T)
    (p : Fixed f x) (h : x ≤ driftMean T q x) (pos : 0 ≤ x) (a : 0 < x i) (j : Q) :
    0 < x j := by
  by_contra! z
  have b (w : Word) : act T w (-x) j ≤ 0 := by
    rw [map_neg,Pi.neg_apply,neg_nonpos]
    exact act_nonneg _ _ pos _
  have g : -x ≤ driftMean T q (-x) := by rw [drift_neg,subinvariant_eq s e st p h a]
  have u : act T [] (-x) j = 0 := by
    rw [act_nil,Module.End.one_apply,Pi.neg_apply,le_antisymm z (pos j),neg_zero]
  have k : Fixed f (-x) := fun j => congrArg Neg.neg (p j)
  obtain ⟨v,t⟩ := st j i
  have m := max_propagate s k g b u v
  rw [List.nil_append,map_neg,Pi.neg_apply,neg_eq_zero] at m
  exact (not_le_of_gt (a.trans_le (act_path pos t))) m.le

end
end WSA
