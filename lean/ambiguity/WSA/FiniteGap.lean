import WSA.Enumeration
import WSA.Instructions
import WSA.Both

/-! Exact finite-budget separation, with arbitrary padding after a stated binary length. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {k q L : ℕ}

def dirLength (q : ℕ) := directCost (mCount q) (mCount q-2) (tourCost q (mCount q))

def pairLength (k : ℕ) := bothCost (mCount k) (mCount k-2) (tourCost (k+2) (mCount k))
  (stepCost (k+2))

/-- The budget in the prescribed direction is attained exactly. -/
theorem finite_directed (hq : 12 ≤ q) (big : q < mCount q)
    (many : 2^(q-1) ≤ mCount q-2) (len : dirLength q ≤ L) :
    ∃ v u, PairAt L v u ∧ d v u = q ∧ mCount q-1 ≤ p v u := by
  obtain ⟨E⟩ := binary_eraser hq le_rfl (by omega) big
  have c := closed_table (q := q) (by omega)
  let A := E.first c (by omega) ∅ (by simp)
  have r := (table_rotor (by omega : 0 < q)).first c
  obtain ⟨v,u,g,h,t⟩ := A.directed (n := mCount q-2) (by omega)
    (Fintype.card_fin q).le r many len
  exact ⟨v,u,g,h,by omega⟩

/-- The two directions have a common start and transitions. Each choice of
the singleton final state solves its own prescribed direction. -/
theorem finite_both (hk : 12 ≤ k) (big : k+2 < mCount k) (len : pairLength k ≤ L) :
    ∃ v u, PairAt L v u ∧ Shared (k+2) v u ∧ max (d v u) (d u v) ≤ k+2 ∧
      mCount k-1 ≤ min (p v u) (p u v) := by
  obtain ⟨E⟩ := binary_eraser hk (by omega) le_rfl big
  obtain ⟨W⟩ := binary_wiring hk
  let a : Fin (k+2) := ⟨k,by omega⟩
  let b : Fin (k+2) := ⟨k+1,by omega⟩
  let s : Fin (k+2) := ⟨11,by omega⟩
  have c := closed_table (q := k+2) (by omega)
  have pin : ∀ i ∈ ({a,b} : Set (Fin (k+2))), k ≤ i.val := by
    intro i hi
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi
    rcases hi with rfl|rfl <;> simp [a,b]
  let A := E.first c (by omega) {a,b} pin
  let J := Wiring.first (a := a) (b := b) (s := s) W c
  have r := (table_rotor (by omega : 0 < k+2)).first c
  obtain ⟨v,u,g,h,t⟩ := A.both J (n := mCount k-2) (by omega)
    (Fintype.card_fin (k+2)).le r len
  exact ⟨v,u,g,h,h.budget,by omega⟩

end
end WSA
