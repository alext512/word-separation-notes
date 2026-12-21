import WSA.Action
import WSA.Invisible

/-! Plug the return word into a balanced eraser. -/
namespace WSA
open ReversalCore
open scoped Classical
noncomputable section

variable {Q : Type} {T : Tab Q} {s a b x y : Q} {H : List Word} {P : Set Q}
  {e u v w : Word} {l n m q L r : ℕ}

theorem Made.fixed (a : Made H e l) (h : ∀ g ∈ H, Single T g x x) : Single T e x x := by
  obtain ⟨xs,sub,rfl,len⟩ := a
  clear len
  induction xs with
  | nil => exact Single.nil _
  | cons g gs ih =>
    obtain ⟨mem,small⟩ := List.cons_subset.mp sub
    rw [List.flatten_cons]
    exact (h g mem).cat (ih small)

theorem Single.choice (e0 : Single T e x x) (h : Single T w x x) (n : ℕ) :
    Single T (WSA.choice n e w) x x := e0.cat ((h.cat e0).repeat _)

theorem Dead.choice (h : Dead T w x) (e0 : Single T e x x) (n : ℕ) :
    Dead T (WSA.choice n e w) x := e0.kill ((h.cat _).repeat (Nat.factorial_pos n))

structure Eraser (T : Tab Q) (s : Q) (P : Set Q) (m l : ℕ) where
  B : Word
  G : Word
  cuts : Cuts B m
  strict : StrictMono (fun i => (cuts.pre i).length)
  len : B.length ≤ l
  same : Balanced G B
  dead : Dead T B s
  mate : Single T G s s
  skips : ∀ i j, i < j → Single T (cuts.skip i j) s s
  keep : ∀ x ∈ P, Single T B x x ∧ Single T G x x ∧
    ∀ i j, i < j → Single T (cuts.skip i j) x x

structure Toggle (T : Tab Q) (s : Q) (P : Set Q) (n l : ℕ) where
  X : Word
  Y : Word
  len : X.length ≤ l
  bal : Balanced X Y
  equal : AgreeEU n X Y
  yes : Single T X s s
  no : Dead T Y s
  keep : ∀ x ∈ P, Single T X x x ∧ Single T Y x x

theorem choiceCost_mono (m n : ℕ) (le : r ≤ l) : choiceCost m n r ≤ choiceCost m n l := by
  have t := Nat.mul_le_mul_left ((m.choose 2 + 3)^n) (Nat.mul_le_mul_left 2 le)
  exact Nat.add_le_add t (Nat.mul_le_mul_left _ (Nat.add_le_add le t))

theorem Eraser.toggle (E : Eraser T s P m l) (room : n+1 < m) :
    Nonempty (Toggle T s P n (choiceCost m n l)) := by
  obtain ⟨e,build,_,_,eq⟩ := E.cuts.invisible E.G room
  have fix (x : Q) (a : Single T E.G x x)
      (b : ∀ i j, i < j → Single T (E.cuts.skip i j) x x) : Single T e x x := by
    apply build.fixed
    intro w h
    rcases E.cuts.mem_family.mp h with rfl|⟨i,j,lt,rfl⟩
    · exact a
    · exact b i j lt
  have init := fix _ E.mate E.skips
  refine ⟨⟨_,_,(E.cuts.choice_cost E.same build).trans (choiceCost_mono _ _ E.len),
    E.same.choice n e,eq,init.choice E.mate _,E.dead.choice init _,?_⟩⟩
  intro x hx
  obtain ⟨b,g,d⟩ := E.keep x hx
  have f := fix _ g d
  exact ⟨f.choice g _,f.choice b _⟩

def directCost (m n l : ℕ) := (2*n^2+n+1)*choiceCost m n l

theorem Toggle.directed [Fintype Q] (Z : Toggle T s P n l) (size : Fintype.card Q ≤ q)
    (rot : Rotates T) (large : 2^(q-1) ≤ n) (length : (2*n^2+n+1)*l ≤ L) :
    ∃ v u, PairAt L v u ∧ WSA.d v u = q ∧ n < p v u := by
  have a : Single T (WSA.directed n Z.X Z.X) s s :=
    ((Z.yes.repeat _).cat Z.yes).cat (Z.yes.repeat _)
  have b : Dead T (WSA.directed n Z.X Z.Y) s := ((Z.yes.repeat _).kill Z.no).cat _
  have bound : (WSA.directed n Z.X Z.X).length ≤ L := by
    rw [len_directed]
    exact (Nat.mul_le_mul_left _ Z.len).trans length
  exact ⟨_,_,directed_pad size rot a b (Z.bal.directed n) bound Z.equal.directed large⟩

theorem Eraser.directed [Fintype Q] (E : Eraser T s P m l) (room : n+1 < m)
    (size : Fintype.card Q ≤ q) (rot : Rotates T) (large : 2^(q-1) ≤ n)
    (length : directCost m n l ≤ L) :
    ∃ v u, PairAt L v u ∧ WSA.d v u = q ∧ n < p v u := by
  obtain ⟨Z⟩ := E.toggle room
  exact Z.directed size rot large length

/-- Apply the same 3-cycle on the left and its square on the right.
The target s becomes a, and the protected sites become b and s. -/
def Toggle.turn (Z : Toggle T s {a,b} n l) (R : Word)
    (hs : Single T R s b) (ha : Single T R a s) (hb : Single T R b a) (len : R.length ≤ r) :
    Toggle T a {b,s} n (l+3*r) where
  X := R ++ Z.X ++ (R++R)
  Y := R ++ Z.Y ++ (R++R)
  len := by simp only [List.length_append]; have := Z.len; omega
  bal := Z.bal.frame _ _
  equal := Z.equal.frame _ _
  yes := (ha.cat Z.yes).cat (hs.cat hb)
  no := (ha.kill Z.no).cat _
  keep := by
    intro x h
    rcases (show x=b ∨ x=s by simpa using h) with rfl|rfl
    · obtain ⟨f,g⟩ := Z.keep a (by simp)
      exact ⟨(hb.cat f).cat (ha.cat hs),(hb.cat g).cat (ha.cat hs)⟩
    · obtain ⟨f,g⟩ := Z.keep b (by simp)
      exact ⟨(hs.cat f).cat (hb.cat ha),(hs.cat g).cat (hb.cat ha)⟩

/-- Small instructions with no unintended output on the specified inputs. -/
structure Wiring (T : Tab Q) (s a b : Q) (r : ℕ) where
  different : a ≠ b
  R : Word
  I : Word
  J : Word
  lenR : R.length ≤ r
  lenI : I.length ≤ r
  lenJ : J.length ≤ r
  rs : Single T R s b
  ra : Single T R a s
  rb : Single T R b a
  ia : endsAt T I a = {a,s}
  ib : Single T I b b
  ja : Single T J a b
  jb : Single T J b a
  js : Single T J s a

structure Controls (T : Tab Q) (a b : Q) (n l : ℕ) where
  U : Word
  V : Word
  len : U.length ≤ l
  bal : Balanced U V
  equal : AgreeEU n U V
  ne : a ≠ b
  ua : Single T U a b
  ub : Single T U b a
  va : Single T V a a
  vb : Dead T V b

theorem fork_drop (e : endsAt T u a = {x,y}) (live : Single T v x z)
    (dead : Dead T v y) : Single T (u ++ v) a z := by
  unfold Single at *
  unfold Dead at *
  rw [ends_append,e,show ({x,y} : Set Q) = {x} ∪ {y} by ext; simp [or_comm],after_union,
    after_singleton,after_singleton,live,dead,Set.union_empty]

theorem fork_live (e : endsAt T u a = {x,y}) (f : Single T v x x) (g : Single T v y y) :
    endsAt T (u ++ v) a = {x,y} := by
  unfold Single at *
  rw [ends_append,e,show ({x,y} : Set Q) = {x} ∪ {y} by ext; simp [or_comm],after_union,
    after_singleton,after_singleton,f,g]

def Toggle.controls (Z : Toggle T s {a,b} n l) (W : Wiring T s a b r) :
    Controls T a b n (3*l+11*r) := by
  let A := Z.turn W.R W.rs W.ra W.rb W.lenR
  let B := A.turn W.R W.ra W.rb W.rs W.lenR
  obtain ⟨sx,sy⟩ := Z.keep a (by simp)
  obtain ⟨tx,ty⟩ := Z.keep b (by simp)
  obtain ⟨ab,_⟩ := A.keep b (by simp)
  obtain ⟨_,as'⟩ := A.keep s (by simp)
  obtain ⟨ba,_⟩ := B.keep a (by simp)
  obtain ⟨_,bs⟩ := B.keep s (by simp)
  let U := W.I ++ (Z.Y ++ A.X ++ B.X) ++ W.J
  let V := W.I ++ (Z.X ++ A.Y ++ B.Y) ++ W.J
  refine ⟨U,V,?_,((Z.bal.symm.cat A.bal).cat B.bal).frame _ _,
    ((Z.equal.symm.cat A.equal).cat B.equal).frame _ _,W.different,?_,?_,?_,?_⟩
  · have := Z.len
    have := A.len
    have := B.len
    have := W.lenI
    have := W.lenJ
    have := Z.bal.len
    simp only [U,List.length_append]
    omega
  · simp only [U,← List.append_assoc]
    exact (((fork_drop W.ia sy Z.no).cat A.yes).cat ba).cat W.ja
  · simp only [U,← List.append_assoc]
    exact (((W.ib.cat ty).cat ab).cat B.yes).cat W.jb
  · have p := fork_live W.ia sx Z.yes
    have p' : endsAt T (W.I ++ Z.X) a = {s,a} := p.trans (by ext; simp [or_comm])
    simp only [V,← List.append_assoc]
    exact ((fork_drop p' as' A.no).cat bs).cat W.js
  · simp only [V,← List.append_assoc]
    obtain ⟨_,t⟩ := A.keep b (by simp)
    exact (((W.ib.cat tx).cat t).kill B.no).cat _

end
end WSA
