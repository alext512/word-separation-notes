import WSA.Finite.Pattern
import WSA.FiniteGap

/-! The two linear mask counts and the 15-site protected example, evaluated in the kernel. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace FiniteMask
open State

set_option maxHeartbeats 1500000 in
theorem fourteen : mCount 14 = 1277 ∧ (mCount 14).choose 2 = 814726 := by
  have t : mCount 14 = 1277 := (count 14).trans (by decide +kernel)
  exact ⟨t,by rw [t,Nat.choose_two_right]⟩

set_option maxHeartbeats 1500000 in
theorem fifteen : mCount 15 = 3264 ∧ (mCount 15).choose 2 = 5325216 := by
  have t : mCount 15 = 3264 := (count 15).trans (by decide +kernel)
  exact ⟨t,by rw [t,Nat.choose_two_right]⟩

theorem protected_example :
    Nonempty (Eraser (binaryTable 17) 11 (Tail 15) 3264 (tourCost 17 3264)) := by
  rw [← fifteen.1]
  exact binary_eraser (by decide) (by decide) (by decide) (by rw [fifteen.1]; decide)

theorem both_costs (L : ℕ) (large : pairLength 15 ≤ L) :
    ∃ v u, PairAt L v u ∧ Shared 17 v u ∧ max (d v u) (d u v) ≤ 17 ∧
      3263 ≤ min (p v u) (p u v) := by
  have h := finite_both (k := 15) (by decide) (by rw [fifteen.1]; decide) large
  rw [fifteen.1] at h
  exact h

end FiniteMask

end
end WSA
