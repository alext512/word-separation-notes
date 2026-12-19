import Finite.Gap

/-! A short marker ending at the first discrepancy. Two periods
would let each final letter be read at the same earlier position. -/
namespace WordSeparation.Gap

abbrev Bits := List Bool

def Occurs (w x : Bits) (t : Nat) :=
  w.length ≤ t ∧ t ≤ x.length ∧ ∀ i < w.length, w[i]? = x[t-w.length+i]?

def ShortPeriod (w : Bits) (k : Nat) :=
  ∃ p, 0 < p ∧ p < k ∧ ∀ i, i+p < w.length → w[i]? = w[i+p]?

variable {w v x y : Bits} {k t i j : Nat}

theorem unique_end (u : w.length = 2*k) (h : v.length = 2*k)
    (same : ∀ i, i+1 < 2*k → w[i]? = v[i]?)
    (pw : ShortPeriod w k) (pv : ShortPeriod v k) :
    w[2*k-1]? = v[2*k-1]? := by
  obtain ⟨p,hp,pk,ep⟩ := pw
  obtain ⟨q,hq,qk,eq⟩ := pv
  let a := 2*k-1-p-q
  have b : a+p+q = 2*k-1 := by unfold a; omega
  calc
    _ = w[a+q]? := by rw [← show a+q+p = 2*k-1 by omega,← ep (a+q) (by omega)]
    _ = v[a+q]? := same _ (by omega)
    _ = v[a]? := (eq _ (by omega)).symm
    _ = w[a]? := (same _ (by omega)).symm
    _ = w[a+p]? := ep _ (by omega)
    _ = v[a+p]? := same _ (by omega)
    _ = _ := by rw [eq (a+p) (by omega),b]

theorem spaced_ends (no : ¬ShortPeriod w k) (a : Occurs w x i)
    (b : Occurs w x j) (earlier : i < j) : i+k ≤ j := by
  apply Classical.byContradiction
  intro small
  apply no
  refine ⟨j-i,by omega,by omega,?_⟩
  intro r hr
  rw [b.2.2 r (by omega),a.2.2 _ hr]
  have := a.1
  rw [show j-w.length+r = i-w.length+(r+(j-i)) by omega]

theorem occurrence_exists (x : Bits) (a : i ≤ t) (b : t ≤ x.length) :
    ∃ w : Bits, w.length = i ∧ Occurs w x t := by
  let w := (x.drop (t-i)).take i
  have h : w.length = i := by
    simp only [w,List.length_take,List.length_drop]
    omega
  refine ⟨w,h,by omega,b,?_⟩
  intro j hj
  rw [h] at hj ⊢
  simp [w,List.getElem?_take,hj,List.getElem?_drop]

theorem first_exists {P : Nat → Prop} (existsP : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j < i, ¬ P j := by
  classical
  obtain ⟨i,hi⟩ := existsP
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : ∃ j < i, P j
    · obtain ⟨j,hj,hp⟩ := h
      exact ih j hj hp
    exact ⟨i,hi,fun j lt p => h ⟨j,lt,p⟩⟩

theorem first_at (len : x.length = y.length) (diff : x ≠ y) :
    ∃ i < x.length, x[i]? ≠ y[i]? ∧ ∀ j < i, x[j]? = y[j]? := by
  classical
  have any : ∃ i : Nat, x[i]? ≠ y[i]? := by
    apply Classical.byContradiction
    intro no
    apply diff
    exact List.ext_getElem? fun i => Classical.byContradiction fun h => no ⟨i,h⟩
  obtain ⟨i,h,lo⟩ := first_exists any
  refine ⟨i,?_,h,fun j hj => Classical.byContradiction (lo j hj)⟩
  apply Classical.byContradiction
  intro g
  apply h
  rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

def Marked (w x y : Bits) (k : Nat) :=
  w.length = 2*k ∧ ¬ShortPeriod w k ∧ ∃ t, Occurs w x t ∧ ¬Occurs w y t

theorem marker (pk : 0 < k) (len : x.length = y.length) (diff : x ≠ y) :
    (∃ i < 2*k, i < x.length ∧ x[i]? ≠ y[i]?) ∨
    ∃ w, Marked w x y k ∨ Marked w y x k := by
  obtain ⟨i,hi,last,same⟩ := first_at len diff
  by_cases a : i < 2*k
  · exact .inl ⟨i,a,hi,last⟩
  obtain ⟨w,hw,ow⟩ := occurrence_exists x (show 2*k ≤ i+1 by omega) hi
  obtain ⟨v,hv,ov⟩ := occurrence_exists y (show 2*k ≤ i+1 by omega) (by omega)
  have f (z u : Bits) (l : z.length = 2*k) (o : Occurs z u (i+1)) :
      z[2*k-1]? = u[i]? := by
    rw [o.2.2 _ (by omega),show i+1-z.length+(2*k-1)=i by omega]
  right
  by_cases h : ShortPeriod w k
  · refine ⟨v,.inr ⟨hv,?_,i+1,ov,fun o => last ((f v x hv o).symm.trans (f v y hv ov))⟩⟩
    intro bad
    apply last
    rw [← f w x hw ow,← f v y hv ov]
    refine unique_end hw hv ?_ h bad
    intro j lt
    rw [ow.2.2 _ (by omega),ov.2.2 _ (by omega),hw,hv]
    exact same _ (by omega)
  exact ⟨w,.inl ⟨hw,h,i+1,ow,fun o => last ((f w x hw ow).symm.trans (f w y hw o))⟩⟩

end WordSeparation.Gap
