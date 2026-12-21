import WSA.Mean.Column
import WSA.Variation.Survival

/-! Equivalence of the row criterion and killing the variation space for a positive weight. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Sample
open Finset
variable {Q : Type} [Fintype Q] {T : Tab Q} {P : Perm Q} {r : Col Q}
  {q t : ℕ} {u w : Word} {x y : Q} {c : ℚ}

theorem extension_max (h : EU T) (r : Col Q) (w : Word) (x : Q) :
    ∃ b, ∀ v, act T (w++v) r x ≤ act T (w++b) r x := by
  let L : Finset (Finset Q) := univ.filter (fun S => ∃ v, rowSet T (w++v) x = S)
  have m (v) : rowSet T (w++v) x ∈ L := mem_filter.mpr ⟨mem_univ _,v,rfl⟩
  have a (v) : act T v r x = ∑ j ∈ rowSet T v x, r j := by
    simp [act_apply,h.indicator,rowSet,sum_filter]
  obtain ⟨S,hS,g⟩ := exists_max_image L (fun S => ∑ j ∈ S, r j)
    (show L.Nonempty from ⟨_,m []⟩)
  obtain ⟨b,rfl⟩ := (mem_filter.mp hS).2
  exact ⟨b,fun v => by rw [a,a]; exact g _ (m v)⟩

theorem persist (s : Spins T P) (p : Fixed P r) (d : r ≤ driftMean T q r)
    (bound : ∀ v, act T (w++v) r x ≤ c) (top : act T (w++u) r x = c) (v : Word) :
    act T (w++(u++v)) r x = c := by
  induction v generalizing u with
  | nil => simpa
  | cons b v ih =>
    rw [← List.singleton_append,← List.append_assoc u [b] v]
    apply ih
    rw [← List.append_assoc]
    cases b
    · rw [act_cat,s.act,Module.End.mul_apply,show shiftOp P r = r from funext p]
      exact top
    · have a : c ≤ (Rotation.sample q).avg (fun a => act T (w++u++turn a) r x) := by
        rw [act_drift,← top]
        exact act_mono _ _ d _
      exact Draw.at_max (fun i _ => by rw [List.append_assoc]; exact bound _) a
        (Rotation.sample_zero q)

theorem maximal_weight (s : Spins T P) (p : Fixed P r) (d : r ≤ driftMean T q r)
    (st : Strong T) (e : EU T) (h : Survives T w x) :
    ∀ v, act T (w++v) r x = act T w r x := by
  obtain ⟨b,hb⟩ := extension_max e r w x
  obtain ⟨z,f⟩ := h b
  obtain ⟨k,g⟩ := st z x
  have high (v : Word) : act T (w++v) r x = act T (w++b) r x := by
    let l := (w++b)++k++(w++v)
    have sub : Path T (w++v) x ≤ Path T l x := fun _ a => path_join (path_join f g) a
    have eq := le_antisymm sub ((h.suffix v).maximal st e l x sub)
    have val_eq : val T (w++v) x = val T l x := by
      funext j
      rw [e.indicator,e.indicator,indic_apply,indic_apply,eq]
    have t : act T (w++v) r x = act T l r x := by rw [act_apply,act_apply,val_eq]
    refine t.trans ?_
    unfold l
    simp only [List.append_assoc]
    exact persist s p d hb (u := b) rfl (k++(w++v))
  intro v
  exact (high v).trans (by simpa using (high []).symm)

theorem no_change (s : Spins T P) (p : Fixed P r) (d : driftMean T q r ≤ r)
    (st : Strong T) (e : EU T) (h : Lasts T w) (v : Word) :
    act T (w++v) r = act T w r := by
  have fixed : Fixed P (-r) := fun i => congrArg Neg.neg (p i)
  have u : -r ≤ driftMean T q (-r) := by rw [drift_neg]; exact neg_le_neg d
  funext i
  by_cases a : RowLive T w i
  · have g := maximal_weight s fixed u st e (h i a) v
    simpa using g
  · have z (y : Q) : val T w i y = 0 := Nat.eq_zero_of_not_pos
      (fun l => a ⟨y,(support _ _ _ _).mp l⟩)
    simp [act_cat,act_apply,z]

theorem settled_one (s : Spins T P) (p : Fixed P r) (d : driftMean T q r ≤ r)
    (st : Strong T) (e : EU T) (h : Lasts T w) (j : ℕ) : Settled T r j w := by
  induction j generalizing w with
  | zero => intro x m; simp [varFlag] at m; simp [m]
  | succ j ih =>
    refine killed_flag (ih h) (fun a => ?_) (fun i => ?_)
    · rw [changeCol,map_sub,← Module.End.mul_apply,← act_cat,no_change s p d st e h,sub_self]
    · rw [← act_cat]
      exact ih (by simpa only [List.nil_append] using h.factor [] (turn i))

theorem settled_iff (s : Spins T P) (p : Weight T P q t r)
    (st : Strong T) (e : EU T) (size : Fintype.card Q ≤ q) :
    Settled T r q w ↔ DetOn T w :=
  ⟨fun a => (a.lasts s p size).detOn st e,
    fun a => settled_one s p.fixed p.drift st e a.lasts q⟩

end Sample

end
end WSA
