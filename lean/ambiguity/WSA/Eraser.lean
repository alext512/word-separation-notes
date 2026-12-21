import WSA.Route
import WSA.Toggle
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Pigeonhole

/-! Form every interval deletion, then repair counts on one of them. -/
namespace WSA
open ReversalCore
open scoped Classical
noncomputable section

variable {N : Tab ℕ} {S : Set ℕ} {q k s m l : ℕ} {B u v w : Word}

theorem bit_counts (w : Word) : w.count false + w.count true = w.length := by
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp [List.count_cons] <;> omega

theorem balanced_of_counts (h : ∀ b, u.count b = v.count b) : Balanced u v :=
  ⟨by rw [← bit_counts u,← bit_counts v,h,h],h⟩

theorem Single.replicate {b : Bool} (h : Single N [b] s s) (n : ℕ) :
    Single N (List.replicate n b) s s := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.replicate_succ]
    exact h.cat ih

theorem collision_mod (f : Fin m → ℕ) (pos : 0 < q) (size : q < m) :
    ∃ i j, i < j ∧ Nat.ModEq q (f i) (f j) := by
  let g : Fin m → Fin q := fun i => ⟨f i % q,Nat.mod_lt _ pos⟩
  obtain ⟨x,y,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simpa using size)
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨x,y,h,congrArg Fin.val e⟩
  · exact ⟨y,x,h,congrArg Fin.val e.symm⟩

def restore (C : Cuts B m) (i j : Fin m) (b : Bool) :=
  (C.pre j).count b - (C.pre i).count b

def filler (C : Cuts B m) (i j : Fin m) : Word :=
  List.replicate (restore C i j false) false ++ List.replicate (restore C i j true) true

theorem filler_count (C : Cuts B m) (i j : Fin m) (b : Bool) :
    (filler C i j).count b = restore C i j b := by
  cases b <;> simp [filler,List.count_replicate]

theorem filler_balanced {C : Cuts B m} (order : OrderedCuts C) {i j : Fin m} (lt : i < j) :
    Balanced (filler C i j ++ C.skip i j) B := by
  apply balanced_of_counts
  intro b
  have eq := congrArg (List.count b) (C.split j)
  rw [List.count_append] at eq
  rw [List.count_append,filler_count,Cuts.skip,List.count_append,restore]
  have := order i j lt b
  omega

def Tail (k : ℕ) : Set ℕ := {x | k ≤ x}

/-- Assumptions involving the two letters only, proved separately for the rotation table. -/
structure BalanceAt (N : Tab ℕ) (q k s : ℕ) : Prop where
  pos : 0 < q
  zero : ∀ n, q ∣ n → ∀ x, Single N (List.replicate n false) x x
  seed : Single N [true] s s
  pins : Pins N k [true]

theorem OrderedCuts.strict {C : Cuts B m} (ord : OrderedCuts C) (dead : Dead N B s)
    (skip : ∀ i j, i < j → Single N (C.skip i j) s s) :
    StrictMono (fun i => (C.pre i).length) := by
  intro i j lt
  have le : (C.pre i).length ≤ (C.pre j).length := by
    rw [← bit_counts,← bit_counts]
    exact Nat.add_le_add (ord _ _ lt _) (ord _ _ lt _)
  apply lt_of_le_of_ne le
  intro e
  have t (x : Fin m) : B.take (C.pre x).length = C.pre x := by
    exact (congrArg (List.take (C.pre x).length) (C.split x).symm).trans List.take_left
  have z : C.skip i j = B := by rw [Cuts.skip,← t i,e,t j,C.split]
  have g := skip _ _ lt
  rw [z] at g
  exact g.ne_dead dead

theorem complete_eraser (h : BalanceAt N q k s) (big : q < m)
    (C : Cuts B m) (len : B.length ≤ l) (ord : OrderedCuts C)
    (dead : Dead N B s) (pin : Pins N k B)
    (skip : ∀ i j, i < j → Single N (C.skip i j) s s ∧ Pins N k (C.skip i j)) :
    Nonempty (Eraser N s (Tail k) m l) := by
  obtain ⟨i,j,lt,e⟩ := collision_mod (fun i => (C.pre i).count false) h.pos big
  have div : q ∣ restore C i j false := (Nat.modEq_iff_dvd' (ord i j lt _)).mp e
  have f (x : ℕ) (a : Single N [true] x x) : Single N (filler C i j) x x :=
    (h.zero _ div x).cat (a.replicate _)
  refine ⟨⟨B,_,C,ord.strict dead (fun i j t => (skip i j t).1),len,filler_balanced ord lt,dead,(f _ h.seed).cat (skip i j lt).1,
    fun x y g => (skip x y g).1,?_⟩⟩
  intro x hx
  exact ⟨(pin x hx).out,(f _ (h.pins x hx).out).cat ((skip i j lt).2 x hx).out,
    fun i j t => ((skip i j t).2 x hx).out⟩

def Cuts.prepend (C : Cuts B m) (w : Word) : Cuts (w++B) m where
  pre := fun i => w ++ C.pre i
  post := C.post
  split := fun i => by rw [List.append_assoc,C.split]

theorem OrderedCuts.prepend {C : Cuts B m} (h : OrderedCuts C) (w : Word) :
    OrderedCuts (C.prepend w) := by
  intro i j lt b
  simp only [Cuts.prepend,List.count_append]
  exact Nat.add_le_add_left (h i j lt b) _

def tourCost (q m : ℕ) := (m+2)*stepCost q

theorem build_eraser (c : ClosedAt N q) (size : q ≤ k+2) (h : BalanceAt N q k s)
    (big : q < m) (X : Fin m → Set ℕ)
    (within : ∀ i, X i ⊆ work k)
    (apart : ∀ i j, i < j → ¬ X i ⊆ X j)
    (start : ∀ i, Move N k {s} (X i))
    (step : ∀ i j, i < j → Route N k (X i) (X j))
    (exit : ∀ i, ∃ w, Finish N k s (X i) w) :
    Nonempty (Eraser N s (Tail k) m (tourCost q m)) := by
  let z : Fin m := ⟨0,by omega⟩
  have reach (i : Fin m) : Route N k (X z) (X i) := by
    rcases eq_or_lt_of_le (show z ≤ i from Nat.zero_le _) with rfl|a
    · exact .refl _ _ _
    · exact step _ _ a
  obtain ⟨B,C,l,f,ord,cut⟩ := tour c size X reach step (exit z) exit
  obtain ⟨w,p,g⟩ := start z
  obtain ⟨u,len,a,y,_,_,_⟩ := shorten_pinned c size p {s} ∅ ∅ ∅
  have pre : endsAt N u s = X z := by rw [← after_singleton,y,g]
  refine complete_eraser h big (C.prepend u) ?_ (ord.prepend u)
    (f.kill (within z) pre) (a.cat f.pins) ?_
  · rw [List.length_append,tourCost,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add l len
  · intro i j lt
    obtain ⟨pi,ti,_⟩ := cut i
    have e : endsAt N (u++C.pre i) s = X i := by rw [ends_append,pre,ti.out]
    have fj := (cut j).2.2
    exact ⟨fj.restore (within i) e (apart i j lt),(a.cat pi).cat fj.pins⟩

def Eraser.first (E : Eraser N s (Tail k) m l) (c : ClosedAt N q) (hs : s < q)
    (P : Set (Fin q)) (hp : ∀ x ∈ P, k ≤ x.val) :
    Eraser (WSA.first N q) ⟨s,hs⟩ P m l where
  B := E.B
  G := E.G
  cuts := E.cuts
  strict := E.strict
  len := E.len
  same := E.same
  dead := Dead.first c E.dead
  mate := Single.first c E.mate
  skips := fun i j e => Single.first c (E.skips i j e)
  keep := by
    intro x h
    obtain ⟨a,b,t⟩ := E.keep x.val (hp x h)
    exact ⟨Single.first c a,Single.first c b,fun i j e => Single.first c (t i j e)⟩

end
end WSA
