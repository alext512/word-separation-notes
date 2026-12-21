import WSA.Variation.Labelled

/-! Theorem 4 with an absolute exponent and ordinary path matrices. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {q t a b k l : ℕ}

def PowerBound (q a k : ℕ) := a ≤ q^k

namespace PowerBound

theorem mul (h : PowerBound q a k) (g : PowerBound q b l) :
    PowerBound q (a*b) (k+l) := by
  unfold PowerBound
  rw [pow_add]
  exact Nat.mul_le_mul h g

theorem pow (h : PowerBound q a k) (n : ℕ) : PowerBound q (a^n) (k*n) := by
  unfold PowerBound
  rw [pow_mul]
  exact Nat.pow_le_pow_left h n

theorem raiseBy (h : PowerBound q a k) (hq : 2 ≤ q) (e : k ≤ l) : PowerBound q a l :=
  Nat.le_trans h (Nat.pow_le_pow_right (by omega) e)

theorem one (q k : ℕ) (hq : 2 ≤ q) : PowerBound q 1 k :=
  Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))

theorem base (q : ℕ) : PowerBound q q 1 := by simp [PowerBound]

theorem two (hq : 2 ≤ q) : PowerBound q 2 1 := by simpa [PowerBound] using hq

theorem add (h : PowerBound q a k) (g : PowerBound q b k) (hq : 2 ≤ q) :
    PowerBound q (a+b) (k+1) := by
  unfold PowerBound at *
  rw [pow_succ]
  exact (Nat.add_le_add h g).trans (by rw [← mul_two]; exact Nat.mul_le_mul_left _ hq)

theorem inc (h : PowerBound q a k) (hq : 2 ≤ q) : PowerBound q (a+1) (k+1) :=
  h.add (one _ _ hq) hq

end PowerBound

def restrictionSize (q t : ℕ) :=
  Labelled.times q * (Rotation.rounds q t * (q*((q+1)^2+1)))

theorem restriction_size (hq : 2 ≤ q) (t : ℕ) :
    restrictionSize q t ≤ q^(46*(t+1)) := by
  have b := PowerBound.base q
  have d := b.inc hq
  have v := PowerBound.two hq
  have k : PowerBound q (Energy.cap q t) (1+16*(t+1)) :=
    b.mul (show PowerBound q (q^(16*(t+1))) (16*(t+1)) from Nat.le_refl _)
  have g : PowerBound q (Energy.budget q t) (1+(1+16*(t+1))*2) := b.mul (k.pow 2)
  have m : PowerBound q (Labelled.times q) 4 := by
    unfold PowerBound Labelled.times
    have r : 4 ≤ q^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_right (q^2) r]
  have z := m.mul (((v.mul (d.pow t)).mul g).mul (b.mul ((d.pow 2).inc hq)))
  exact z.raiseBy hq (by omega)

/-- This condition includes every continuation, including the empty continuation.
Nonzero rows are precisely those with an outgoing W path. -/
def Restriction (q t : ℕ) (W : Word) :=
  ∀ (Q : Type) [Fintype Q], Fintype.card Q ≤ q → ∀ T : Tab Q, Strong T → EU T →
    RotorClass T t →
      (¬ CompletePaths T → val T W = 0) ∧ (CompletePaths T → DetOn T W)

theorem simultaneous_restriction (hq : 2 ≤ q) (ht : t ≤ q) :
    ∃ W : Word, 0 < W.length ∧ W.length ≤ q^(46*(t+1)) ∧ Restriction q t W := by
  obtain ⟨W,d,good⟩ := Labelled.all_tables q (Rotation.attempt q t)
  have r := Rotation.rounds_pos hq t
  have s (v : Word) (h : (Rotation.attempt q t).Gets v) :=
    trials_size (n := Rotation.rounds q t) (fun _ => Rotation.block_size) h
  obtain ⟨lo,hi⟩ := trials_size s d
  have lp : 0 < Labelled.times q := by unfold Labelled.times; omega
  refine ⟨W,lt_of_lt_of_le (Nat.mul_pos lp (Nat.mul_pos r (by omega))) lo,
    hi.trans (restriction_size hq t),?_⟩
  intro Q _ size T st e s
  have a := (good Q size T (Labelled.eligible_rotor hq ht size s e st)).detOn st e
  exact ⟨a.incomplete,fun _ => a⟩

end
end WSA
