import WSA.Variation.Boost

/-! Survival, row maximality and determinism of every restricted continuation. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {Q : Type} {T : Tab Q} {w u v : Word} {x y z : Q}

def RowLive (T : Tab Q) (w : Word) (x : Q) := ∃ y, Path T w x y

def Survives (T : Tab Q) (w : Word) (x : Q) :=
  ∀ v, RowLive T (w++v) x

def RowMax (T : Tab Q) (w : Word) (x : Q) :=
  ∀ u y, Path T w x ≤ Path T u y → Path T u y ≤ Path T w x

def CompletePaths (T : Tab Q) := ∀ w, ∃ x, RowLive T w x

def DetOn (T : Tab Q) (w : Word) :=
  ∀ u x, RowLive T w x → ∃! y, Path T (w++u) x y ∧ RowLive T w y

def Lasts (T : Tab Q) (w : Word) :=
  ∀ x, RowLive T w x → Survives T w x

theorem DetOn.lasts (h : DetOn T w) : Lasts T w := by
  intro i g v
  obtain ⟨j,b,_⟩ := h v i g
  exact ⟨j,b.1⟩

theorem Survives.suffix (h : Survives T w x) (v : Word) : Survives T (w++v) x :=
  fun z => by rw [List.append_assoc]; exact h _

theorem RowLive.prefix (a : RowLive T (w++v) x) : RowLive T w x := by
  obtain ⟨j,g⟩ := a
  rw [path_append] at g
  obtain ⟨i,p,_⟩ := g
  exact ⟨i,p⟩

theorem Survives.complete (h : Survives T w x) : CompletePaths T := by
  intro u
  obtain ⟨j,g⟩ := h u
  rw [path_append] at g
  obtain ⟨i,_,p⟩ := g
  exact ⟨i,j,p⟩

variable [Fintype Q]

theorem CompletePaths.some_row (h : CompletePaths T) : ∃ w x, Survives T w x := by
  by_contra! e
  have kill (S : Finset Q) : ∃ v, ∀ i ∈ S, ¬ RowLive T v i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨[],by simp⟩
    | @insert i S ni ih =>
      obtain ⟨w,g⟩ := ih
      have n := e w i
      unfold Survives at n
      push_neg at n
      obtain ⟨v,z⟩ := n
      refine ⟨w++v,fun j l => ?_⟩
      rcases Finset.mem_insert.mp l with rfl|a
      · exact z
      · exact fun t => g j a t.prefix
  obtain ⟨v,r⟩ := kill Finset.univ
  obtain ⟨i,g⟩ := h v
  exact r i (Finset.mem_univ _) g

theorem RowMax.survives (h : RowMax T w x) (st : Strong T) (a : CompletePaths T) :
    Survives T w x := by
  obtain ⟨u,i,s⟩ := a.some_row
  obtain ⟨j,b⟩ := s []
  rw [List.append_nil] at b
  obtain ⟨v,k⟩ := st j x
  have m := h (u++v++w) i (fun _ g => path_join (path_join b k) g)
  intro z
  obtain ⟨l,p⟩ := ((s.suffix v).suffix w) z
  rw [path_append] at p
  obtain ⟨y,d,g⟩ := p
  exact ⟨l,path_join (m _ d) g⟩

def rowSet (T : Tab Q) (u : Word) (i : Q) := Finset.univ.filter (Path T u i)

theorem row_height (e : EU T) (u : Word) (i : Q) :
    act T u (fun _ => 1) i = ((rowSet T u i).card : ℚ) := by
  simp [act_apply,e.indicator,rowSet,← Finset.sum_filter]

theorem Survives.maximal (h : Survives T w x) (st : Strong T) (e : EU T) : RowMax T w x := by
  intro u i le j g
  by_contra ne
  obtain ⟨v,r⟩ := st j i
  obtain ⟨b,top⟩ := max_row e (fun _ => 1) i
  obtain ⟨l,m⟩ := h (v++b)
  rw [path_append] at m
  obtain ⟨k,a,d⟩ := m
  have sub : rowSet T b i ⊆ rowSet T (u++(v++b)) i := by
    intro y t
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,path_join g (path_join r (Finset.mem_filter.mp t).2)⟩
  have strict : rowSet T b i ⊂ rowSet T (u++(v++b)) i := by
    refine ⟨sub,fun back => ?_⟩
    have z := (Finset.mem_filter.mp (back (Finset.mem_filter.mpr
      ⟨Finset.mem_univ l,path_join (le _ a) d⟩))).2
    exact ne ((e.cut (le _ a) d g (path_join r z)) ▸ a)
  have bound := top (u++(v++b))
  rw [row_height e,row_height e] at bound
  exact not_le_of_gt (Finset.card_lt_card strict) (Nat.cast_le.mp bound)

theorem Lasts.detOn (h : Lasts T w) (st : Strong T) (e : EU T) : DetOn T w := by
  intro u i a
  obtain ⟨y,b⟩ := h i a (u++w)
  rw [← List.append_assoc,path_append] at b
  obtain ⟨j,g,r⟩ := b
  have max := (h j ⟨y,r⟩).maximal st e
  have le := max ((w++u)++w) i (fun _ m => path_join g m)
  refine ⟨j,⟨g,y,r⟩,?_⟩
  rintro k ⟨t,z,d⟩
  exact e.cut t d g (le z (path_join t d))

theorem detOn_iff_maximal (st : Strong T) (e : EU T) (a : CompletePaths T) :
    DetOn T w ↔ ∀ x, RowLive T w x → RowMax T w x :=
  ⟨fun h i b => (h.lasts i b).maximal st e,fun m =>
    Lasts.detOn (fun i b => (m i b).survives st a) st e⟩

theorem DetOn.incomplete (h : DetOn T w) (n : ¬ CompletePaths T) : val T w = 0 := by
  ext i j
  exact Nat.eq_zero_of_not_pos fun p => n (h.lasts i ⟨j,(support _ _ _ _).mp p⟩).complete

omit [Fintype Q] in
theorem Lasts.factor (h : Lasts T w) (u v : Word) : Lasts T (u++w++v) := by
  intro i a z
  obtain ⟨j,r⟩ := a.prefix
  rw [path_append] at r
  obtain ⟨k,g,b⟩ := r
  obtain ⟨l,m⟩ := h k ⟨j,b⟩ (v++z)
  exact ⟨l,by simpa only [List.append_assoc] using path_join g m⟩

theorem Settled.lasts {f : Equiv.Perm Q} {q t : ℕ} {r : Col Q}
    (h : Settled T r q w) (s : Spins T f) (p : Weight T f q t r)
    (size : Fintype.card Q ≤ q) : Lasts T w := by
  rintro i ⟨j,b⟩ u
  have g : 0 ≤ r := fun k => (p.pos k).le
  apply act_live (x := r)
  rw [h.future s p.fixed size u]
  exact (p.pos j).trans_le (act_path g b)

theorem Settled.constant {f : Equiv.Perm Q} {q t : ℕ} {r : Col Q}
    (h : Settled T r q w) (s : Spins T f) (p : Weight T f q t r)
    (size : Fintype.card Q ≤ q) (st : Strong T) (a : RowLive T w x) (b : RowLive T w y) :
    act T w r x = act T w r y := by
  have hle (i j : Q) (m : RowLive T w i) : act T w r j ≤ act T w r i := by
    obtain ⟨k,u⟩ := m
    obtain ⟨v,z⟩ := st k j
    have g := act_path (act_nonneg T w (show 0 ≤ r from fun l => (p.pos l).le)) (path_join u z)
    rwa [← Module.End.mul_apply,← act_cat,List.append_assoc,h.future s p.fixed size] at g
  exact le_antisymm (hle y x b) (hle x y a)

end
end WSA
