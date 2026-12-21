import WSA.Variation.Window
import WSA.Variation.Exceptional

/-! The rational variation flag, its stable layer and the invariant for all future words. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {Q : Type} [Fintype Q] {T : Tab Q} {f : Equiv.Perm Q} {r x : Col Q}
  {q k j : ℕ} {A : Op Q} {U : Space Q}

def changeCol (T : Tab Q) (r : Col Q) (a : ℕ) := act T (turn a) r - r

def growSpace (T : Tab Q) (r : Col Q) (U : Space Q) :=
  Submodule.span ℚ {y | y ∈ U ∨ (∃ a, changeCol T r a = y) ∨
    ∃ a x, x ∈ U ∧ act T (turn a) x = y}

def varFlag (T : Tab Q) (r : Col Q) : ℕ → Space Q
  | 0 => ⊥
  | j+1 => growSpace T r (varFlag T r j)

def Kills (A : Op Q) (U : Space Q) := ∀ x ∈ U, A x = 0

def Settled (T : Tab Q) (r : Col Q) (q : ℕ) (w : Word) :=
  Kills (act T w) (varFlag T r q)

theorem flag_le {V : Space Q} (h : varFlag T r j ≤ V) (b : ∀ a, changeCol T r a ∈ V)
    (a : ∀ k, ∀ x ∈ varFlag T r j, act T (turn k) x ∈ V) :
    varFlag T r (j+1) ≤ V := by
  rw [varFlag,growSpace]
  apply Submodule.span_le.mpr
  rintro _ (m|⟨k,rfl⟩|⟨k,y,m,rfl⟩)
  · exact h m
  · exact b _
  · exact a _ _ m

theorem flag_step (T : Tab Q) (r : Col Q) (j : ℕ) :
    varFlag T r j ≤ varFlag T r (j+1) := by
  intro x m
  rw [varFlag]
  apply Submodule.subset_span
  exact Or.inl m

theorem flag_mono (T : Tab Q) (r : Col Q) : Monotone (varFlag T r) :=
  monotone_nat_of_le_succ (flag_step T r)

theorem flag_change (T : Tab Q) (r : Col Q) (j a : ℕ) :
    changeCol T r a ∈ varFlag T r (j+1) := by
  rw [varFlag]
  apply Submodule.subset_span
  exact Or.inr (Or.inl ⟨a,rfl⟩)

theorem flag_turn (m : x ∈ varFlag T r j) (a : ℕ) :
    act T (turn a) x ∈ varFlag T r (j+1) := by
  rw [varFlag]
  apply Submodule.subset_span
  exact Or.inr (Or.inr ⟨a,x,m,rfl⟩)

theorem flag_shift (s : Spins T f) (p : Fixed f r) (j : ℕ) :
    Invar (shiftOp f) (varFlag T r j) := by
  induction j with
  | zero =>
    intro x h
    simp [varFlag] at h
    simp [h]
  | succ j ih =>
    change varFlag T r (j+1) ≤ (varFlag T r (j+1)).comap (shiftOp f)
    have g (a : ℕ) (x : Col Q) : shiftOp f (act T (turn a) x) = act T (turn (a+1)) x := by
      simp only [s.turn,pow_succ',Module.End.mul_apply]
    apply flag_le
    · exact fun x h => Submodule.mem_comap.mpr (flag_step T r j (ih _ h))
    · intro a
      apply Submodule.mem_comap.mpr
      rw [changeCol,map_sub,g,show shiftOp f r = r from funext p]
      exact flag_change _ _ _ _
    · intro a x h
      apply Submodule.mem_comap.mpr
      rw [g]
      exact flag_turn h _

theorem flag_stable (T : Tab Q) (r : Col Q) (size : Fintype.card Q ≤ q) :
    varFlag T r (q+1) = varFlag T r q := by
  obtain ⟨n,l,g⟩ := plateau size (flag_mono T r)
  clear size
  induction q, l using Nat.le_induction with
  | base => exact g
  | succ j _ ih =>
    rw [varFlag,ih]
    exact ih

theorem flag_word (s : Spins T f) (p : Fixed f r) (size : Fintype.card Q ≤ q)
    (w : Word) : Invar (act T w) (varFlag T r q) := by
  induction w with
  | nil => rw [act_nil]; exact fun _ h => h
  | cons b w ih =>
    rw [← List.singleton_append,act_cat]
    intro x m
    rw [Module.End.mul_apply]
    cases b
    · rw [s.act]
      exact flag_shift s p _ _ (ih _ m)
    · exact flag_stable T r size ▸ flag_turn (ih x m) 0

theorem flag_difference (s : Spins T f) (p : Fixed f r) (size : Fintype.card Q ≤ q)
    (w : Word) : act T w r - r ∈ varFlag T r q := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [← List.singleton_append,act_cat,Module.End.mul_apply]
    have h := flag_word s p size [b] _ ih
    rw [map_sub] at h
    have g : act T [b] r - r ∈ varFlag T r q := by
      cases b
      · rw [s.act,show shiftOp f r = r from funext p,sub_self]
        exact (varFlag T r q).zero_mem
      · exact flag_stable T r size ▸ flag_change T r q 0
    simpa only [sub_add_sub_cancel] using (varFlag T r q).add_mem h g

theorem killed_flag (h : Kills A (varFlag T r j)) (b : ∀ a, A (changeCol T r a) = 0)
    (a : ∀ i, Kills (A * act T (turn i)) (varFlag T r j)) : Kills A (varFlag T r (j+1)) := by
  have g : varFlag T r (j+1) ≤ LinearMap.ker A := flag_le
    (fun x k => LinearMap.mem_ker.mpr (h x k)) (fun k => LinearMap.mem_ker.mpr (b k))
    (fun k x m => LinearMap.mem_ker.mpr (a k x m))
  exact fun _ m => LinearMap.mem_ker.mp (g m)

theorem Settled.prefix {u : Word} (h : Settled T r q u) (v : Word) :
    Settled T r q (v++u) := by
  intro x m
  rw [act_cat,Module.End.mul_apply,h _ m,map_zero]

theorem Settled.suffix {u : Word} (h : Settled T r q u) (s : Spins T f)
    (p : Fixed f r) (size : Fintype.card Q ≤ q) (v : Word) : Settled T r q (u++v) := by
  intro x m
  rw [act_cat,Module.End.mul_apply]
  exact h _ (flag_word s p size v x m)

theorem Settled.future {u : Word} (h : Settled T r q u) (s : Spins T f)
    (p : Fixed f r) (size : Fintype.card Q ≤ q) (v : Word) :
    act T (u++v) r = act T u r := by
  rw [act_cat,Module.End.mul_apply]
  exact sub_eq_zero.mp (by rw [← map_sub]; exact h _ (flag_difference s p size v))

omit [Fintype Q] in
theorem ordinary_layer {F : ℕ → Space Q} (h : Invar (shiftOp f) (F (j+1)))
    (ord : ¬ Exceptional f F j) (kill : Kills A (F j)) (m : x ∈ F (j+1)) (a : ℕ) :
    A ((shiftOp f ^ a) x) = A x := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have g : (shiftOp f - 1) ((shiftOp f ^ a) x) ∈ F j :=
      Classical.byContradiction fun t => ord ⟨_,h.power a x m,t⟩
    have r := kill _ g
    rw [LinearMap.sub_apply,Module.End.one_apply,map_sub,sub_eq_zero] at r
    rw [pow_succ',Module.End.mul_apply,r,ih]

end
end WSA
