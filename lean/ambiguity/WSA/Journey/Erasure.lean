import WSA.Journey.Collector
import WSA.Journey.Backward

/-! Erasure by six descending operations. The exact support from the entire working set is V*. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Journey

open Transport

variable {q k n : ℕ}

def dots (n : ℕ) : Set ℕ := {x | x%2=0 ∧ x < 2*n}
def lastSix : Finset ℕ := {0,2,4,6,8,10}
def holes : Finset ℕ := {3,5,7,9,11,13}
def survivors (k : ℕ) := Finset.range k \ holes
def erasure (q : ℕ) := spell q [10,8,6,4,2,0]

theorem last_shape (hk : 14 ≤ k) :
    Good k lastSix ∧ (lastSix : Set ℕ) = dots 6 ∧ lastSix.card = 6 := by
  have c : lastSix.card = 6 := by decide
  refine ⟨⟨⟨?_,by omega,?_⟩,by omega,by omega⟩,?_,c⟩
  · intro i hi
    simp [lastSix] at hi
    omega
  · refine ⟨0,by omega,fun i hi => ?_⟩
    simp [lastSix,flag,Away] at *
    omega
  · ext i
    simp [lastSix,dots]
    omega

theorem survivor_shape (hk : 14 ≤ k) :
    Within k (survivors k) ∧ DualMarked k (survivors k) ∧ (survivors k).card + 6 = k := by
  have a : Within k holes := by
    intro i hi
    simp [holes] at hi
    omega
  refine ⟨missing_inside _ _,⟨3,by omega,fun i hi => ?_⟩,?_⟩
  · simp [survivors,holes,Away] at *
    omega
  · have := missing_size a
    rw [show holes.card = 6 by decide] at this
    exact this

theorem erase_tight (h : 6 ≤ q) (l : 2*n+1 < q) :
    Tight (binaryTable q) (spell q (sweep 0 n)) (dots n) ∅ := by
  induction n with
  | zero =>
    rw [show dots 0 = ∅ by ext i; simp [dots]]
    exact .nil _ _
  | succ n ih =>
    rw [sweep,spell,zero_add]
    apply Tight.cat _ (ih (by omega))
    have p := (tile_spec h (show 2*n+3 < q by omega)).2
    constructor
    · rw [after,p]
      ext i
      simp only [cell_out,dots,Set.mem_setOf]
      omega
    · rw [back_rev,after,rev_path,p]
      ext i
      simp only [cell_in,dots,Set.mem_setOf,Set.mem_compl_iff]
      omega

theorem erase (hk : 14 ≤ k) (h : k ≤ q) :
    (erasure q).length = 6*(q+6) ∧ Pins (binaryTable q) k (erasure q) ∧
    Tight (binaryTable q) (erasure q) ↑lastSix ∅ ∧
    after (binaryTable q) (erasure q) (work k) = ↑(survivors k) := by
  have order : [10,8,6,4,2,0] = sweep 0 6 := rfl
  have e : 6 ≤ q := by omega
  have t := fits_sweep (b := 0) (n := 6) (k := k) (by omega)
  obtain ⟨l,p,r⟩ := spell_spec e h t
  rw [length_sweep] at l
  rw [erasure,order,(last_shape hk).2.1]
  refine ⟨l,p,erase_tight e (by omega),?_⟩
  rw [r,even_sweep (by omega)]
  ext i
  simp [evenState,survivors,holes]
  omega

end Journey

end
end WSA
