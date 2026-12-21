import WSA.Journey.Sweep

/-! The two decreasing parity sweeps and the final R₂, including the endpoints of both parities. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Journey

open Transport

variable {q k n j : ℕ}

def evenState (k n i : ℕ) : Set ℕ :=
  {x | x < k ∧ (x%2=0 ∨ x ≤ 2*i+1 ∨ 2*n+1 < x)}

theorem even_sweep (l : 2*n+1 < k) :
    effect (sweep 0 n) (work k) = evenState k n 0 := by
  have t : work k = evenState k n n := by
    ext x
    simp only [work,evenState,Set.mem_setOf]
    omega
  rw [t]
  apply sweep_effect (evenState k n)
  intro i hi
  ext x
  simp only [cell_out,evenState,Set.mem_setOf]
  omega

def oddState (k i : ℕ) : Set ℕ :=
  {x | x < k ∧ ((x%2=0 ∧ x ≤ 2*i+2) ∨ (x=1 ∧ 0 < i))}

theorem odd_sweep (l : 2*n+2 < k) :
    effect (sweep 1 n) (oddState k n) = ({0,2} : Set ℕ) := by
  have t : oddState k 0 = ({0,2} : Set ℕ) := by
    ext x
    simp only [oddState,Set.mem_setOf,Set.mem_insert_iff,Set.mem_singleton_iff]
    omega
  rw [← t]
  apply sweep_effect (oddState k)
  intro i hi
  ext x
  simp only [cell_out,oddState,Set.mem_setOf]
  omega

def evens (k : ℕ) := sweep 0 ((k-2)/2)
def odds (k : ℕ) := sweep 1 ((k-3)/2)
def collect (k : ℕ) := (evens k ++ odds k) ++ [2]

theorem even_positions (k j : ℕ) : j ∈ evens k ↔ j+3 < k ∧ j%2 = 0 := by
  rw [evens,mem_sweep]
  omega

theorem odd_positions (k j : ℕ) : j ∈ odds k ↔ j+3 < k ∧ j%2 = 1 := by
  rw [odds,mem_sweep]
  omega

theorem collect_fits (hk : 6 ≤ k) : Fits k (collect k) := by
  intro j hj
  simp only [collect,List.mem_append,even_positions,odd_positions,List.mem_singleton] at hj
  omega

theorem collect_length (hk : 6 ≤ k) : (collect k).length = k-2 := by
  simp only [collect,List.length_append,evens,odds,length_sweep,List.length_singleton]
  omega

theorem collect_effect (hk : 6 ≤ k) : effect (collect k) (work k) = ({0} : Set ℕ) := by
  have t : evenState k ((k-2)/2) 0 = oddState k ((k-3)/2) := by
    ext x
    simp only [evenState,oddState,Set.mem_setOf]
    omega
  rw [collect,evens,odds,effect_append,effect_append,even_sweep (by omega),t,
    odd_sweep (by omega),effect,effect]
  ext i
  simp [cell_out]
  omega

def H (q k : ℕ) : Word := spell q (collect k)

theorem collection (hk : 6 ≤ k) (h : k ≤ q) :
    (H q k).length = (k-2)*(q+6) ∧ Pins (binaryTable q) k (H q k) ∧
    after (binaryTable q) (H q k) (work k) = {0} := by
  obtain ⟨l,p,e⟩ := spell_spec (hk.trans h) h (collect_fits hk)
  rw [collect_length hk] at l
  exact ⟨l,p,(e _).trans (collect_effect hk)⟩

end Journey

end
end WSA
