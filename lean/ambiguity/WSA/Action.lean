import WSA.Costs

/-! Exact endpoint sets in the unrestricted machine. -/
namespace WSA
open ReversalCore
open scoped Classical
noncomputable section

variable {Q : Type} {T : Tab Q} {a b c d x y z : Q} {u v w : Word} {n L q : ℕ}

def image (R : Rel Q) (S : Set Q) : Set Q := {y | ∃ x ∈ S, R x y}

def after (T : Tab Q) (w : Word) (S : Set Q) := image (Path T w) S
def endsAt (T : Tab Q) (w : Word) (x : Q) : Set Q := {y | Path T w x y}

def Single (T : Tab Q) (w : Word) (x y : Q) : Prop := endsAt T w x = {y}
def Dead (T : Tab Q) (w : Word) (x : Q) : Prop := endsAt T w x = ∅

theorem single_iff : Single T w x y ↔ ∀ z, Path T w x z ↔ z = y := by
  exact Set.ext_iff

theorem dead_iff : Dead T w x ↔ ∀ z, ¬ Path T w x z := by
  simp [Dead,endsAt,Set.ext_iff]

theorem Single.path (h : Single T w x y) : Path T w x y := (single_iff.mp h y).mpr rfl

theorem Single.unique (h : Single T w x y) (p : Path T w x z) : z = y :=
  (single_iff.mp h _).mp p

theorem Single.ne_dead (h : Single T w x y) : ¬ Dead T w x :=
  fun k => dead_iff.mp k _ h.path

theorem Single.unique_target (h : Single T w x y) (k : Single T w x z) : y = z :=
  k.unique h.path

theorem image_comp (R S : Rel Q) (U : Set Q) : image (R ⨾ S) U = image S (image R U) := by
  ext j
  constructor
  · rintro ⟨i,m,k,h,r⟩
    exact ⟨k,⟨i,m,h⟩,r⟩
  · rintro ⟨k,⟨i,m,h⟩,r⟩
    exact ⟨i,m,k,h,r⟩

theorem after_append (T : Tab Q) (u v : Word) (S : Set Q) :
    after T (u ++ v) S = after T v (after T u S) := by
  rw [after,path_append,image_comp]
  rfl

@[simp] theorem after_nil (T : Tab Q) (S : Set Q) : after T [] S = S := by
  ext i
  simp [after,image]

@[simp] theorem after_empty (T : Tab Q) (w : Word) : after T w ∅ = ∅ := by
  ext i
  simp [after,image]

@[simp] theorem after_singleton (T : Tab Q) (w : Word) (x : Q) :
    after T w {x} = endsAt T w x := by
  ext i
  simp [after,image,endsAt]

theorem after_union (T : Tab Q) (w : Word) (S R : Set Q) :
    after T w (S ∪ R) = after T w S ∪ after T w R := by
  ext j
  constructor
  · rintro ⟨i,m,e⟩
    exact m.elim (fun h => Or.inl ⟨i,h,e⟩) (fun h => Or.inr ⟨i,h,e⟩)
  · rintro (⟨i,h,e⟩|⟨i,h,e⟩)
    · exact ⟨i,Or.inl h,e⟩
    · exact ⟨i,Or.inr h,e⟩

theorem after_mono (T : Tab Q) (w : Word) {S R : Set Q} (h : S ⊆ R) :
    after T w S ⊆ after T w R := by
  rintro j ⟨i,m,e⟩
  exact ⟨i,h m,e⟩

theorem ends_append (T : Tab Q) (u v : Word) (x : Q) :
    endsAt T (u ++ v) x = after T v (endsAt T u x) := by
  unfold endsAt after image
  rw [path_append]
  rfl

theorem Single.nil (x : Q) : Single T [] x x := by
  rw [single_iff]
  intro y
  exact eq_comm

theorem Single.thenEnds (h : Single T u x y) (v : Word) :
    endsAt T (u ++ v) x = endsAt T v y := by
  rw [ends_append,show endsAt T u x = {y} from h,after_singleton]

theorem Single.cat (h : Single T u x y) (k : Single T v y z) : Single T (u ++ v) x z := by
  unfold Single
  rw [h.thenEnds]
  exact k

theorem Single.kill (h : Single T u x y) (k : Dead T v y) : Dead T (u ++ v) x := by
  unfold Dead
  rw [h.thenEnds]
  exact k

theorem Dead.cat (h : Dead T u x) (v : Word) : Dead T (u ++ v) x := by
  unfold Dead at *
  rw [ends_append,h,after_empty]

theorem Single.repeat (h : Single T w x x) (n : ℕ) : Single T (copies w n) x x := by
  induction n with
  | zero => exact .nil _
  | succ n ih => rw [copies_succ]; exact h.cat ih

theorem Dead.repeat (h : Dead T w x) (hn : 0 < n) : Dead T (copies w n) x := by
  cases n with
  | zero => contradiction
  | succ n => rw [copies_succ]; exact h.cat _

/-- Only the padding letter has to act everywhere as a permutation. -/
def Rotates (T : Tab Q) : Prop :=
  ∃ f : Q ≃ Q, ∀ i, Single T [false] i (f i)

theorem Rotates.power (h : Rotates T) (n : ℕ) :
    ∃ f : Q ≃ Q, ∀ i, Single T (List.replicate n false) i (f i) := by
  obtain ⟨f,g⟩ := h
  induction n with
  | zero => exact ⟨Equiv.refl _,fun i => Single.nil _⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih
    refine ⟨f.trans a,fun i => ?_⟩
    rw [List.replicate_succ]
    exact (g i).cat (b _)

def point (T : Tab Q) (x y : Q) : ReversalCore.NFA Q := ⟨x,fun z => z = y,T⟩

theorem point_iff (T : Tab Q) (w : Word) (x y : Q) :
    (point T x y).accepts w ↔ Path T w x y := by simp [ReversalCore.NFA.accepts,point]

theorem Single.separate (a : Single T u x y) (b : Single T v x z) (ne : y ≠ z) :
    (point T x y).separates u v :=
  ⟨(point_iff _ _ _ _).mpr a.path,fun p => ne (b.unique ((point_iff _ _ _ _).mp p))⟩

theorem Single.separate_dead (a : Single T u x y) (b : Dead T v x) :
    (point T x y).separates u v :=
  ⟨(point_iff _ _ _ _).mpr a.path,fun p => dead_iff.mp b _ ((point_iff _ _ _ _).mp p)⟩

/-- A common transition table and start, changing a single final state. -/
def Shared (q : ℕ) (u v : Word) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q), Fintype.card Q ≤ q ∧ ∃ (T : Tab Q) (x y z : Q),
    y ≠ z ∧ Single T u x y ∧ Single T v x z

theorem Shared.ne (h : Shared q u v) : u ≠ v := by
  obtain ⟨_,_,_,_,_,_,_,ne,a,b⟩ := h
  intro e
  subst v
  exact ne (a.unique_target b)

theorem Shared.budget (h : Shared q u v) : max (WSA.d u v) (WSA.d v u) ≤ q := by
  obtain ⟨_,_,le,T,x,y,z,ne,a,b⟩ := h
  exact max_le ((d_le (nfa_bound _ (a.separate b ne))).trans le)
    ((d_le (nfa_bound _ (b.separate a ne.symm))).trans le)

theorem Shared.witness (h : Shared q u v) :
    ∃ (Q : Type) (_ : Fintype Q), Fintype.card Q ≤ q ∧ ∃ (T : Tab Q) (x y z : Q),
      y ≠ z ∧ (point T x y).separates u v ∧ (point T x z).separates v u := by
  obtain ⟨Q,f,le,T,x,y,z,ne,a,b⟩ := h
  exact ⟨Q,f,le,T,x,y,z,ne,a.separate b ne,b.separate a ne.symm⟩

theorem directed_pad [Fintype Q] (size : Fintype.card Q ≤ q) (rot : Rotates T)
    (a : Single T u x y) (b : Dead T v x) (bal : Balanced u v) (len : u.length ≤ L)
    (h : PolyLE n u v) (large : 2^(q-1) ≤ n) :
    PairAt L (pad L u) (pad L v) ∧ WSA.d (pad L u) (pad L v) = q ∧
      n < p (pad L u) (pad L v) := by
  have ne : u ≠ v := by intro e; subst v; exact a.ne_dead b
  have pair := bal.padAt ne len
  have hard := (h.pad bal L).lt pair.diff
  obtain ⟨f,hf⟩ := rot.power (L-u.length)
  have good : Single T (pad L u) x (f y) := a.cat (hf _)
  have bad : Dead T (pad L v) x := b.cat _
  have small := (d_le (nfa_bound _ (good.separate_dead bad))).trans size
  refine ⟨pair,le_antisymm small ?_,hard⟩
  by_contra! less
  have hi := (cost_chain pair.diff).2
  exact (not_le_of_gt hard)
    (hi.1.trans (hi.2.trans ((Nat.pow_le_pow_right (by decide) (Nat.le_sub_one_of_lt less)).trans large)))

theorem shared_pad [Fintype Q] (size : Fintype.card Q ≤ q) (rot : Rotates T)
    (a : Single T u x y) (b : Single T v x z) (ne : y ≠ z) (bal : Balanced u v)
    (len : u.length ≤ L) (h : PolyEq n u v) :
    PairAt L (pad L u) (pad L v) ∧ Shared q (pad L u) (pad L v) ∧
      n < min (p (pad L u) (pad L v)) (p (pad L v) (pad L u)) := by
  have diff : u ≠ v := by intro e; subst v; exact ne (a.unique_target b)
  have pair := bal.padAt diff len
  obtain ⟨f,hf⟩ := rot.power (L-u.length)
  have left : Single T (pad L u) x (f y) := a.cat (hf _)
  have right : Single T (pad L v) x (f z) := by unfold pad; rw [← bal.len]; exact b.cat (hf _)
  exact ⟨pair,⟨Q,_,size,T,x,f y,f z,fun k => ne (f.injective k),left,right⟩,
    (h.pad bal L).lt_min pair.diff⟩

end
end WSA
