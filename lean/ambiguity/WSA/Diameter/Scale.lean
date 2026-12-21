import WSA.Diameter.SparsePower

/-! Numeric data shared by the diameter and identity constructions. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Diameter

structure Budget (n r b : ℕ) : Prop where
  positive : 0 < n
  bits : 0 < r
  size : n ≤ 2^r
  square : n*r ≤ b^2
  poly : 1000*(r+1)^3 ≤ b
  degree : 2000000 ≤ b
  prime : 1000000 * (Nat.sqrt n + 1) ≤ b

variable {n r b d : ℕ}

theorem Budget.pos (h : Budget n r b) : 0 < b := lt_of_lt_of_le (by decide) h.degree

theorem Budget.sqrt (h : Budget n r b) : n ≤ b^2 :=
  (Nat.le_mul_of_pos_right _ h.bits).trans h.square

theorem Budget.pins (h : Budget n r b) : Fintype.card (Pins (8*r)) + 2 ≤ b := by
  have t := pins_card (8*r)
  apply le_trans _ h.poly
  nlinarith [Nat.zero_le (r^3)]

theorem Budget.short (h : Budget n r b) :
    r * (653 + Fintype.card (Pins (8*r))) ≤ b := by
  apply le_trans _ h.poly
  nlinarith [Nat.mul_le_mul_left r (pins_card (8*r))]

theorem Budget.low (h : Budget n r b) : r ≤ b := by
  apply le_trans _ h.poly
  nlinarith [Nat.zero_le (r^3)]

theorem Budget.square_bits (h : Budget n r b) : (r+1)^2 ≤ b := by
  apply le_trans _ h.poly
  nlinarith [Nat.zero_le (r^3)]

set_option exponentiation.threshold 700 in
theorem Budget.factor (h : Budget n r b) (cap : d ≤ n) {a : ℕ} (e : a ≤ 2^(27*b)) :
    d^653 * (d ^ Fintype.card (Pins (8*r)) * a) ≤ 2^(28*b) := by
  have u := Nat.pow_le_pow_left (cap.trans h.size) (653 + Fintype.card (Pins (8*r)))
  rw [← pow_mul] at u
  rw [← mul_assoc,← pow_add]
  refine (Nat.mul_le_mul (u.trans (Nat.pow_le_pow_right (by decide) h.short)) e).trans_eq ?_
  rw [← pow_add,show b+27*b = 28*b by omega]

end Diameter

end
end WSA
