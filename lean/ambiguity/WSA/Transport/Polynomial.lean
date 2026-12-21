import WSA.Transport.Dual
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Explicit polynomial costs in terms of both the total and the working degree. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Transport

variable {q k : ℕ}

theorem cell_cost (h : 6 ≤ q) : q+6 ≤ cost q := by unfold cost; omega

theorem cost_eq (q : ℕ) :
    cost q = 128*q^3 + 32*q^4*(q+1)^2 + 2*q := by
  unfold cost outsideCost doubleCost pairCost adjacentCost tripleCost evenCost shiftCost
  ring

theorem cost_le (h : 1 ≤ q) : cost q ≤ 258*q^6 := by
  rw [cost_eq]
  have x : q^3 ≤ q^6 := Nat.pow_le_pow_right h (by decide)
  have y : q ≤ q^6 := by simpa using Nat.pow_le_pow_right h (show 1 ≤ 6 by decide)
  calc
    _ ≤ 128*q^6 + 32*q^4*(2*q)^2 + 2*q^6 := by
      have u : q+1 ≤ 2*q := by omega
      gcongr
    _ = _ := by ring

theorem cost_work (hk : 2 ≤ k) (s : k ≤ q) (size : q ≤ k+2) :
    cost q ≤ 16512*k^6 := by
  have y : q ≤ 2*k := by omega
  calc
    _ ≤ 258*q^6 := cost_le (by omega)
    _ ≤ 258*(2*k)^6 := by gcongr
    _ = _ := by ring

theorem local_word (hq : 6 ≤ q) {j : ℕ} (hj : j+3 < q) :
    ∃ w, List.length w = q+6 ∧ Path (binaryTable q) w = cell j := by
  obtain ⟨n,l,e⟩ := align hj (b := 2) (by omega)
  refine ⟨zeros n ++ ones 6 ++ zeros (q-n),?_,?_⟩
  · simp [zeros,ones]; omega
  funext x y
  apply propext
  rw [conjugated_path (table_rotor (by omega : 0 < q)) l,ones_six]
  exact cell_congr (rotor l).injective e x y

end Transport

end
end WSA
