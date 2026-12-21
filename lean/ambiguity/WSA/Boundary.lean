import WSA.Sharp
import WSA.Window

/-! Small boundary checks for the sharpness example and the singleton promise. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

/-- The antichain-size obstruction already occurs with three cuts and two states. -/
theorem sharp_two :
    ∀ e l, Made ((chainCuts 2).family (passChain 2)) e l →
      (point (chain 2) 0 0).separates (choice 2 e (passChain 2)) (choice 2 e (stopChain 2)) := by
  intro e l a
  obtain ⟨g,b⟩ := chain_fixes (by decide : 2 ≤ 2) 0 rfl
  have t := a.fixed b
  exact (t.choice g 2).separate_dead ((stop_dead _).choice t 2)

/-- The three local rows used to copy, merge and erase in the binary table. -/
theorem cell_check (q : ℕ) :
    (∀ y, Path (binaryTable q) (ones 6) 4 y ↔ y=2 ∨ y=4) ∧
    Single (binaryTable q) (ones 6) 3 3 ∧ Single (binaryTable q) (ones 6) 5 3 ∧
    Dead (binaryTable q) (ones 6) 2 := by
  rw [single_iff,single_iff,dead_iff,ones_six]
  simp [cell,eq_comm]

/-- At the minimum working size the marker can touch the right boundary. -/
theorem right_boundary :
    Marked 12 {0,1,2,6,8,10} ∧ ¬ Marked 5 {0,2,4} := by
  constructor
  · refine ⟨6,le_rfl,fun x h => ?_⟩
    simp [Away,flag] at *
    omega
  · rintro ⟨a,l,_⟩
    omega

end
end WSA
