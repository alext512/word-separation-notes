import WSA.Variation.Labelled

/-! The exact count for nonempty labelled tables in §7. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Labelled

abbrev PositiveIndex (q : ℕ) := Σ n : Fin q, Tab (Fin (n.val+1))

theorem exact_count (q : ℕ) : Fintype.card (PositiveIndex q) =
    ∑ n : Fin q, 2^(2*(n.val+1)^2) := by
  unfold PositiveIndex
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro n _
  simp only [Tab,RelationTable,Fintype.card_fun,Fintype.card_bool,Fintype.card_prop,
    Fintype.card_fin,← pow_mul]
  congr 1
  ring

theorem nonempty_count (q : ℕ) :
    Fintype.card (PositiveIndex q) ≤ q * 2^(2*q^2) ∧ q * 2^(2*q^2) < 2^(3*q^2) := by
  constructor
  · rw [exact_count]
    have a (n : Fin q) : 2^(2*(n.val+1)^2) ≤ (2:ℕ)^(2*q^2) :=
      Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left n.isLt 2))
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun n _ => a n)
  · have l : q < 2^(q^2) := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right
      (by decide) (by nlinarith))
    rw [show 3*q^2 = q^2 + 2*q^2 by ring,pow_add]
    exact Nat.mul_lt_mul_of_pos_right l (by positivity)

end Labelled

end
end WSA
