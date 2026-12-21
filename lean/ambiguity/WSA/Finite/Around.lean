import WSA.Finite.Pattern

/-! Exact suffix test for the separate unprotected traversal allowing wraparound. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace FiniteMask
open Finset State

/-- The extra five positions allow exactly the windows that start strictly
before the end of the word. The weight restrictions force length at least 12. -/
def Around (N : ℕ) (w : Word) : Prop :=
  w.length = N ∧ 6 ≤ w.count true ∧ w.count true+6 ≤ N ∧ Occurs (w++w.take 5)

def detect : State → Word → Bool
  | s, [] => decide (s = found)
  | s, b::w => detect (step s b) w

theorem detect_iff (s : State) (w : Word) : detect s w = true ↔ Hit s w := by
  induction w generalizing s with
  | nil => simp [detect,hit_empty]
  | cons b w ih => rw [detect,ih,hit_step]

def put (v : Word) (b : Bool) := if v.length = 5 then v else v++[b]

theorem put_eq (v w : Word) (b : Bool) :
    (put v b ++ w).take 5 = (v ++ b::w).take 5 := by
  unfold put
  split
  · rename_i h
    rw [List.take_append_of_le_length h.ge,List.take_append_of_le_length h.ge]
  · simp

def finalState (N : ℕ) (s : State) (j : ℕ) (v : Word) :=
  decide (6 ≤ j ∧ j+6 ≤ N) && detect s (v.take 5)

def cyclicBag (N : ℕ) : ℕ → State → ℕ → Word → Finset Word
  | 0, s, j, v => if finalState N s j v then {[]} else ∅
  | n+1, s, j, v =>
    ((cyclicBag N n (step s false) j (put v false)).map (push false)) ∪
    ((cyclicBag N n (step s true) (j+1) (put v true)).map (push true))

theorem mem_cyclicBag (N n : ℕ) (s : State) (j : ℕ) (v w : Word) :
    w ∈ cyclicBag N n s j v ↔ w.length = n ∧ 6 ≤ j+w.count true ∧
      j+w.count true+6 ≤ N ∧ Hit s (w ++ (v++w).take 5) := by
  induction n generalizing s j v w with
  | zero =>
    cases w with
    | nil =>
      rw [cyclicBag]
      split <;> simp_all [finalState,detect_iff,and_assoc]
    | cons b w => rw [cyclicBag]; split <;> simp
  | succ n ih =>
    rw [cyclicBag,mem_union,mem_map,mem_map]
    cases w with
    | nil => simp [push]
    | cons b w =>
      cases b <;> simp [push,ih,put_eq,hit_step,List.count_cons,Nat.add_assoc,Nat.add_comm,
        Nat.add_left_comm]

def cyclicTotal (N : ℕ) : ℕ → State → ℕ → Word → ℕ
  | 0, s, j, v => if finalState N s j v then 1 else 0
  | n+1, s, j, v =>
    cyclicTotal N n (step s false) j (put v false) +
    cyclicTotal N n (step s true) (j+1) (put v true)

theorem card_cyclicBag (N n : ℕ) (s : State) (j : ℕ) (v : Word) :
    (cyclicBag N n s j v).card = cyclicTotal N n s j v := by
  induction n generalizing s j v with
  | zero => rw [cyclicBag,cyclicTotal]; split <;> simp
  | succ n ih =>
    have d (A B : Finset Word) : Disjoint (A.map (push false)) (B.map (push true)) := by
      refine disjoint_left.mpr ?_
      intro w a b
      obtain ⟨u,_,rfl⟩ := mem_map.mp a
      obtain ⟨v,_,e⟩ := mem_map.mp b
      simp [push] at e
    rw [cyclicBag,cyclicTotal,card_union_of_disjoint (d _ _),card_map,card_map,ih,ih]

def cycles (q : ℕ) := cyclicBag q q start 0 []
def cycleCount (q : ℕ) := (cycles q).card

theorem mem_cycles (q : ℕ) (w : Word) : w ∈ cycles q ↔ Around q w := by
  rw [cycles,mem_cyclicBag,Around,zero_add,List.nil_append]
  rfl

theorem cycle_count (q : ℕ) : cycleCount q = cyclicTotal q q start 0 [] :=
  card_cyclicBag _ _ _ _ _

end FiniteMask

end
end WSA
