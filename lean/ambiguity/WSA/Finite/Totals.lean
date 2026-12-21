import WSA.Finite.Smaller
import WSA.Finite.Census

/-! The two labelled table totals through three states, including the existence of multiple paths. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace FiniteTable
open Finset FiniteRelation

theorem count_three :
    (tested 3 Within).card = 33490 ∧ (tested 3 EU).card = 12502 := by
  have a := padded_count le_rfl Within Within (fun _ _ a => a.within)
  have b := padded_count le_rfl EU EU (fun _ _ a => a.eu)
  rw [total_three] at a b
  exact ⟨a.trans inside_tested,b.trans whole_tested⟩

theorem census :
    total (fun _ => Within) = 33641 ∧ total (fun _ => multiple) = 21022 := by
  simp only [total,total_multiple,count_one.1,count_one.2,count_two.1,count_two.2,
    count_three.1,count_three.2]
  decide

end FiniteTable

end
end WSA
