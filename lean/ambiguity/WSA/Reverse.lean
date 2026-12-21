import WSA.Action

/-! Exact inverse images, isolated labelled sites and tight subset moves. -/
namespace WSA
open ReversalCore
open scoped Classical
noncomputable section

variable {Q : Type} {T : Tab Q} {x y z : Q} {S R U : Set Q} {u v w : Word}

def back (T : Tab Q) (w : Word) (S : Set Q) : Set Q :=
  {x | ∃ y ∈ S, Path T w x y}

def revTab (T : Tab Q) : Tab Q := fun b => opp (T b)

@[simp] theorem rev_rev (T : Tab Q) : revTab (revTab T) = T := rfl

theorem rev_path (T : Tab Q) (w : Word) :
    Path (revTab T) w.reverse = opp (Path T w) := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [List.reverse_cons,path_append,ih,path_bit,path_cons,opp_comp]
    rfl

theorem back_rev (T : Tab Q) (w : Word) (S : Set Q) :
    back T w S = after (revTab T) w.reverse S := by
  unfold after image
  rw [rev_path]
  rfl

theorem after_rev (T : Tab Q) (w : Word) (S : Set Q) :
    after T w S = back (revTab T) w.reverse S := by
  rw [back_rev,rev_rev,List.reverse_reverse]

theorem back_append (T : Tab Q) (u v : Word) (S : Set Q) :
    back T (u ++ v) S = back T u (back T v S) := by
  simp only [back_rev,List.reverse_append,after_append]

@[simp] theorem back_nil (T : Tab Q) (S : Set Q) : back T [] S = S := by
  rw [back_rev,List.reverse_nil,after_nil]

/-- A labelled site travels alone in both orientations. -/
structure Rigid (T : Tab Q) (w : Word) (x y : Q) : Prop where
  out : Single T w x y
  into : ∀ i, Path T w i y → i=x

theorem Rigid.path (h : Rigid T w x y) : Path T w x y := h.out.path

theorem Rigid.rev (h : Rigid T w x y) : Rigid (revTab T) w.reverse y x := by
  constructor
  · rw [single_iff,rev_path]
    intro i
    exact ⟨h.into i,fun e => e.symm ▸ h.path⟩
  · rw [rev_path]
    intro i p
    exact h.out.unique p

theorem Rigid.of_sets (f : after T w {x} = {y}) (g : back T w {y} = {x}) :
    Rigid T w x y := by
  rw [after_singleton] at f
  refine ⟨f,fun i h => ?_⟩
  have m : i ∈ back T w {y} := ⟨y,rfl,h⟩
  rw [g] at m
  exact m

theorem Rigid.fwd (h : Rigid T w x y) : after T w {x} = {y} := by
  rw [after_singleton]
  exact h.out

theorem Rigid.bwd (h : Rigid T w x y) : back T w {y} = {x} := by
  rw [back_rev]
  exact h.rev.fwd

theorem Rigid.nil (x : Q) : Rigid T [] x x := ⟨Single.nil _,fun _ p => p⟩

theorem Rigid.cat (a : Rigid T u x y) (b : Rigid T v y z) : Rigid T (u++v) x z := by
  refine ⟨a.out.cat b.out,?_⟩
  rw [path_append]
  rintro i ⟨j,e,h⟩
  exact a.into i (by rwa [← b.into j h])

theorem Rigid.after (h : Rigid T w x y) (S : Set Q) : y ∈ WSA.after T w S ↔ x ∈ S := by
  constructor
  · rintro ⟨i,m,e⟩
    rwa [← h.into i e]
  · intro m
    exact ⟨x,m,h.path⟩

theorem Rigid.back (h : Rigid T w x y) (S : Set Q) : x ∈ WSA.back T w S ↔ y ∈ S := by
  rw [back_rev]
  exact h.rev.after _

/-- Backward reachability of the complement is exact, including for partial tables. -/
structure Tight (T : Tab Q) (w : Word) (S R : Set Q) : Prop where
  out : after T w S = R
  inv : back T w Rᶜ = Sᶜ

theorem Tight.of_survival (out : after T w S = R)
    (ok : ∀ i, i ∉ S → ∃ j, j ∉ R ∧ Path T w i j) : Tight T w S R := by
  refine ⟨out,?_⟩
  ext i
  constructor
  · rintro ⟨j,m,e⟩ p
    exact m (out ▸ (show j ∈ after T w S from ⟨i,p,e⟩))
  · exact ok i

theorem Tight.survives (h : Tight T w S R) (i : Q) (p : i ∉ S) :
    ∃ j, j ∉ R ∧ Path T w i j := by
  change i ∈ back T w Rᶜ
  rw [h.inv]
  exact p

theorem Tight.nil (T : Tab Q) (S : Set Q) : Tight T [] S S :=
  ⟨after_nil _ _,back_nil _ _⟩

theorem Tight.cat (a : Tight T u S R) (b : Tight T v R U) : Tight T (u++v) S U :=
  ⟨by rw [after_append,a.out,b.out],by rw [back_append,b.inv,a.inv]⟩

theorem Tight.rev (h : Tight T w S R) : Tight (revTab T) w.reverse Rᶜ Sᶜ :=
  ⟨by rw [← back_rev,h.inv],by rw [compl_compl,compl_compl,← after_rev,h.out]⟩

theorem Tight.by_perm (f : Q ≃ Q) (act : ∀ i, Rigid T w i (f i))
    (h : ∀ i, f i ∈ R ↔ i ∈ S) : Tight T w S R := by
  apply Tight.of_survival
  · ext j
    obtain ⟨i,rfl⟩ := f.surjective j
    rw [(act i).after,h]
  · intro i hi
    exact ⟨f i,fun m => hi ((h i).mp m),(act i).path⟩

/-- Sites numbered from k onward are individually protected. -/
def Pins (T : Tab ℕ) (k : ℕ) (w : Word) := ∀ i ≥ k, Rigid T w i i

variable {N : Tab ℕ} {k q : ℕ}

theorem Pins.nil (T : Tab ℕ) (k : ℕ) : Pins T k [] := fun i _ => Rigid.nil i

theorem Pins.cat (a : Pins N k u) (b : Pins N k v) : Pins N k (u++v) :=
  fun i hi => (a i hi).cat (b i hi)

theorem Pins.rev (h : Pins N k w) : Pins (revTab N) k w.reverse := fun i hi => (h i hi).rev

theorem Pins.inside (h : Pins N k w) {i j : ℕ} (a : i < k) (p : Path N w i j) : j < k := by
  by_contra! e
  have := (h j e).into i p
  omega

def ClosedAt (T : Tab ℕ) (q : ℕ) := ∀ b, Pins T q [b]

theorem ClosedAt.word (c : ClosedAt N q) (w : Word) : Pins N q w := by
  induction w with
  | nil => exact Pins.nil _ _
  | cons b w ih => exact (c b).cat ih

theorem ClosedAt.rev (c : ClosedAt N q) : ClosedAt (revTab N) q := fun b => (c b).rev

def first (N : Tab ℕ) (q : ℕ) : Tab (Fin q) := fun b i j => N b i.val j.val

theorem first_path (c : ClosedAt N q) (w : Word) (i j : Fin q) :
    Path (first N q) w i j ↔ Path N w i.val j.val := by
  induction w generalizing i with
  | nil => exact Fin.ext_iff
  | cons b w ih =>
    constructor
    · rintro ⟨z,e,h⟩
      exact ⟨z.val,e,(ih z).mp h⟩
    · rintro ⟨z,e,h⟩
      have hz := (c b).inside i.isLt (j := z) (by rw [path_bit]; exact e)
      exact ⟨⟨z,hz⟩,e,(ih _).mpr h⟩

theorem Single.first (c : ClosedAt N q) {i j : Fin q} (h : Single N w i.val j.val) :
    Single (WSA.first N q) w i j := by
  rw [single_iff]
  intro z
  rw [first_path c,single_iff.mp h,Fin.ext_iff]

theorem Dead.first (c : ClosedAt N q) {i : Fin q} (h : Dead N w i.val) :
    Dead (WSA.first N q) w i := by
  rw [dead_iff]
  intro z
  rw [first_path c]
  exact dead_iff.mp h _

end
end WSA
