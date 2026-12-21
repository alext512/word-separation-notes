import WSA.Finite.Products

/-! Formal finite checks for the exact three-state strict-inclusion count in §16. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace FiniteRelation
open Finset

def allowedCount (X : Grid) := 2^(9 - weight (cyclic X))

def strictCount (X : Grid) :=
  allowedCount X - 2^(weight (permittedGrid X) - weight (cyclic X))

theorem allowed_eq (X : Grid) : allowedCount X = (eligible (edges X)).card := by
  rw [allowedCount,weight_eq,cyclic_eq,eligible_count,Fintype.card_fin,show (3:ℕ)^2 = 9 by decide]

theorem strict_eq (X : Grid) : strictCount X = (proper 3 (edges X)).card := by
  rw [strictCount,allowed_eq,weight_eq,weight_eq,cyclic_eq,permitted_eq,
    proper_count _ (by rw [Fintype.card_fin] : Fintype.card Site ≤ 3)]

theorem count_allowed :
    (allPairs Site).card = enumerate allowedCount := by
  rw [all_card,enumerate_edges allowedCount (fun X => (eligible X).card) allowed_eq]

theorem count_strict :
    (strictPairs Site 3).card = enumerate strictCount := by
  rw [strict_card,enumerate_edges strictCount (fun X => (proper 3 X).card) strict_eq]

set_option maxHeartbeats 1500000 in
theorem tested : (allPairs Site).card = 54027 := count_allowed.trans (by decide +kernel)

set_option maxHeartbeats 3000000 in
theorem strict : (strictPairs Site 3).card = 13188 := count_strict.trans (by decide +kernel)

end FiniteRelation

end
end WSA
