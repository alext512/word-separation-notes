import WSA.MaskWord

/-! Exact counting of linear occurrences of 101010 with the weight restrictions of §16. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace FiniteMask
open Finset

/-- States are lengths of the longest matching suffix until the first success. -/
inductive State
  | start | one | two | three | four | five | found
  deriving DecidableEq

open State

def step : State → Bool → State
  | start, false => start
  | start, true => one
  | one, false => two
  | one, true => one
  | two, false => start
  | two, true => three
  | three, false => four
  | three, true => one
  | four, false => start
  | four, true => five
  | five, false => found
  | five, true => one
  | found, _ => found

def Occurs (w : Word) : Prop := ∃ i : ℕ, (w.drop i).take 6 = stripes

theorem occurs_nil : ¬ Occurs [] := by simp [Occurs,stripes]

theorem occurs_cons (b : Bool) (w : Word) :
    Occurs (b::w) ↔ (b::w).take 6 = stripes ∨ Occurs w := by
  constructor
  · rintro ⟨i,h⟩
    cases i with
    | zero => exact Or.inl h
    | succ i => exact Or.inr ⟨i,h⟩
  · rintro (h|⟨i,h⟩)
    · exact ⟨0,h⟩
    · exact ⟨i+1,h⟩

def Hit : State → Word → Prop
  | start, w => Occurs w
  | one, w => Occurs (true::w)
  | two, w => Occurs (true::false::w)
  | three, w => Occurs (true::false::true::w)
  | four, w => Occurs (true::false::true::false::w)
  | five, w => Occurs (true::false::true::false::true::w)
  | found, _ => True

theorem hit_empty (s : State) : Hit s [] ↔ s = found := by
  cases s <;> simp [Hit,occurs_cons,occurs_nil,stripes,List.take]

theorem hit_step (s : State) (b : Bool) (w : Word) :
    Hit s (b::w) ↔ Hit (step s b) w := by
  cases s <;> cases b <;> simp [Hit,step,occurs_cons,stripes,List.take]

theorem exact_pattern (N : ℕ) (w : Word) :
    PatternWord N w ↔
    w.length = N ∧ 6 ≤ w.count true ∧ w.count true + 6 ≤ N ∧ Hit start w := by
  unfold PatternWord
  refine and_congr_right fun len => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨i,_,h⟩
    exact ⟨i,h⟩
  · rintro ⟨i,h⟩
    have t := congrArg List.length h
    rw [List.length_take,List.length_drop,len,show stripes.length = 6 from rfl] at t
    exact ⟨i,by omega,h⟩

def push (b : Bool) : Word ↪ Word :=
  ⟨List.cons b,fun _ _ h => (List.cons.inj h).2⟩

def bag (N : ℕ) : ℕ → State → ℕ → Finset Word
  | 0, s, j => if s = found ∧ 6 ≤ j ∧ j+6 ≤ N then {[]} else ∅
  | n+1, s, j => ((bag N n (step s false) j).map (push false)) ∪
      ((bag N n (step s true) (j+1)).map (push true))

theorem mem_bag (N n : ℕ) (s : State) (j : ℕ) (w : Word) :
    w ∈ bag N n s j ↔
      w.length = n ∧ 6 ≤ j + w.count true ∧ j + w.count true + 6 ≤ N ∧ Hit s w := by
  induction n generalizing s j w with
  | zero =>
    cases w with
    | nil =>
      rw [bag,hit_empty]
      split <;> simp_all [and_comm,and_left_comm]
    | cons b w => rw [bag]; split <;> simp
  | succ n ih =>
    rw [bag,mem_union,mem_map,mem_map]
    cases w with
    | nil => simp [push]
    | cons b w =>
      cases b <;> simp [push,ih,hit_step,List.count_cons,Nat.add_assoc,Nat.add_comm,
        Nat.add_left_comm]

def total (N : ℕ) : ℕ → State → ℕ → ℕ
  | 0, s, j => if s = found ∧ 6 ≤ j ∧ j+6 ≤ N then 1 else 0
  | n+1, s, j => total N n (step s false) j + total N n (step s true) (j+1)

theorem card_bag (N n : ℕ) (s : State) (j : ℕ) :
    (bag N n s j).card = total N n s j := by
  induction n generalizing s j with
  | zero => rw [bag,total]; split <;> simp
  | succ n ih =>
    have d (A B : Finset Word) : Disjoint (A.map (push false)) (B.map (push true)) := by
      refine disjoint_left.mpr ?_
      intro w a b
      obtain ⟨u,_,rfl⟩ := mem_map.mp a
      obtain ⟨v,_,e⟩ := mem_map.mp b
      simp [push] at e
    rw [bag,total,card_union_of_disjoint (d _ _),card_map,card_map,ih,ih]

theorem count (k : ℕ) : mCount k = total k k start 0 := by
  obtain ⟨M,h,p⟩ := literal_masks k
  have a : M = bag k k start 0 := by
    ext w
    rw [p,exact_pattern,mem_bag,zero_add]
  rw [← h,a,card_bag]

end FiniteMask

end
end WSA
