import WSA.Finite.Around

/-! Numbers of cuts and deletion pairs in the cyclic variant. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace FiniteMask

set_option maxHeartbeats 8000000 in
theorem cyclic_fourteen : cycleCount 14 = 1822 ∧ (cycleCount 14).choose 2 = 1658931 := by
  have t : cycleCount 14 = 1822 := (cycle_count 14).trans (by decide +kernel)
  exact ⟨t,by rw [t,Nat.choose_two_right]⟩

set_option maxHeartbeats 8000000 in
theorem cyclic_fifteen : cycleCount 15 = 4530 ∧ (cycleCount 15).choose 2 = 10258185 := by
  have t : cycleCount 15 = 4530 := (cycle_count 15).trans (by decide +kernel)
  exact ⟨t,by rw [t,Nat.choose_two_right]⟩

end FiniteMask

end
end WSA
