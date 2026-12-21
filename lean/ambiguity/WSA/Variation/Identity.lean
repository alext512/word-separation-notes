import WSA.Costs
import Mathlib.Data.Fintype.Pigeonhole

/-! The exact minimum h_T, with no imported quantitative estimate. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {q k : ℕ} {u v : Word}

def CommonLength (q k : ℕ) :=
  ∃ x y : Word, x.length = k ∧ y.length = k ∧ x ≠ y ∧ EqualAction (Fin q) x y

def hT (q : ℕ) := sInf {k | CommonLength q k}

theorem finite_hT (q : ℕ) : ∃ k, CommonLength q k := by
  let R := Table (Fin q) → Fin q → Fin q
  let k := Fintype.card R + 1
  let key (i : Fin k) := (List.range k).map fun j => decide (i.val = j)
  let act (i : Fin k) : R := fun T x => run T (key i) x
  obtain ⟨i,j,d,g⟩ := Fintype.exists_ne_map_eq_of_card_lt act (by simp [k])
  refine ⟨k,key i,key j,by simp [key],by simp [key],?_,
    fun T x => congrFun (congrFun g T) x⟩
  intro e
  have t := List.getElem_of_eq e (i := i.val) (by simp [key])
  apply d
  exact Fin.ext (by simpa [key,eq_comm] using t)

theorem hT_spec (q : ℕ) : CommonLength q (hT q) :=
  Nat.sInf_mem (show {k | CommonLength q k}.Nonempty from finite_hT q)

theorem hT_le (h : CommonLength q k) : hT q ≤ k :=
  Nat.sInf_le h

theorem hT_pos (q : ℕ) : 0 < hT q := by
  obtain ⟨x,y,a,b,d,_⟩ := hT_spec q
  by_contra! e
  have z : hT q = 0 := by omega
  rw [z,List.length_eq_zero_iff] at a b
  exact d (a.trans b.symm)

theorem equalAction_iff : EqualAction (Fin q) u v ↔ ¬ DAtMost q u v := by
  refine ⟨EqualAction.excludes,fun h T x => ?_⟩
  exact Classical.byContradiction fun g => h (distinguish (numbers q) (by simp) T x g)

theorem cat_left_eq {x y : Word} (l : u.length = v.length) (e : u++x = v++y) : u = v := by
  have h := congrArg (List.take u.length) e
  simpa only [List.take_left,show (v++y).take u.length = v by rw [l,List.take_left]] using h

theorem balanced_hT (q : ℕ) :
    ∃ x y, PairAt (2*hT q) x y ∧ EqualAction (Fin q) x y := by
  obtain ⟨u,v,a,b,d,g⟩ := hT_spec q
  refine ⟨u++v,v++u,⟨⟨by simp [a,b],fun i => by simp [Nat.add_comm]⟩,
    by simp [a,b,two_mul],fun e => d (cat_left_eq (a.trans b.symm) e)⟩,?_⟩
  intro T x
  rw [run_append,run_append,g T x,g T]

end
end WSA
