import WSA.FiniteGap
import Mathlib.Data.Nat.Choose.Bounds

/-! An explicit common binary spelling bound, before passage to real exponential estimates. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {q k m n x y i j : ℕ}

def Cost (q x i : ℕ) := x ≤ (2^q)^i

theorem Cost.of_le (h : x ≤ 2^q) : Cost q x 1 := by simpa [Cost] using h

theorem Cost.small (hq : 12 ≤ q) (h : x ≤ 12) : Cost q x 1 :=
  .of_le (h.trans (hq.trans (Nat.le_of_lt Nat.lt_two_pow_self)))

theorem Cost.up (h : Cost q x i) (e : i ≤ j) : Cost q x j :=
  h.trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) e)

theorem Cost.mul (h : Cost q x i) (g : Cost q y j) : Cost q (x*y) (i+j) := by
  rw [Cost,pow_add]
  exact Nat.mul_le_mul h g

theorem Cost.pow (h : Cost q x i) (t : ℕ) : Cost q (x^t) (i*t) := by
  rw [Cost,pow_mul]
  exact Nat.pow_le_pow_left h _

theorem Cost.add (h : Cost q x i) (g : Cost q y i) (hq : 12 ≤ q) :
    Cost q (x+y) (i+1) := by
  rw [Cost,pow_succ']
  have a : 2 ≤ 2^q := by have : q < 2^q := Nat.lt_two_pow_self; omega
  exact (Nat.add_le_add h g).trans ((two_mul _).symm.le.trans (Nat.mul_le_mul_right _ a))

theorem step_bound (q : ℕ) : Cost q (stepCost q) 8 := by
  rw [Cost,stepCost,← pow_mul,Nat.mul_comm]

theorem tour_bound (hq : 12 ≤ q) (h : m ≤ 2^q) : Cost q (tourCost q m) 10 :=
  ((Cost.of_le h).add (Cost.small hq (by decide)) hq).mul (step_bound q)

theorem choice_bound (hq : 12 ≤ q) (a : m ≤ 2^q) (b : n ≤ 2^q) :
    Cost q (choiceCost m n (tourCost q m)) (4*2^q+13) := by
  have C : Cost q (m.choose 2) 2 := (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left a _)
  have G := C.add ((Cost.small (x := 3) hq (by decide)).up (by decide : 1 ≤ 2)) hq
  have P := (G.pow n).up (Nat.mul_le_mul_left _ b)
  have L := tour_bound hq a
  have T := P.mul ((Cost.small hq (by decide : 2 ≤ 12)).mul L)
  have F : Cost q n.factorial (2^q) :=
    (Nat.factorial_le_pow n).trans ((Nat.pow_le_pow_left b n).trans
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) b))
  have D := F.mul ((L.up (j := 3*2^q+11) (by omega)).add T hq)
  exact ((T.up (j := 2^q+(3*2^q+11+1)) (by omega)).add D hq).up (by omega)

theorem block_bounds (hq : 12 ≤ q) (b : n ≤ 2^q) :
    Cost q (2*n^2+n+1) 5 ∧ Cost q (expand n) 7 := by
  have C := Cost.of_le b
  have d := Cost.small hq (by decide : 2 ≤ 12)
  have e := Cost.small hq (by decide : 1 ≤ 12)
  have f := d.mul (C.pow 2)
  exact ⟨(f.add (C.up (by decide)) hq).add (e.up (by decide)) hq,
    (f.add (e.up (by decide)) hq).mul ((d.mul C).add (e.up (by decide)) hq)⟩

theorem full_cost (hq : 12 ≤ q) (a : m ≤ 2^q) (b : n ≤ 2^q) :
    Cost q (directCost m n (tourCost q m)) (25*2^q) ∧
      Cost q (bothCost m n (tourCost q m) (stepCost q)) (25*2^q) := by
  have t : q < 2^q := Nat.lt_two_pow_self
  have E := choice_bound hq a b
  obtain ⟨p,r⟩ := block_bounds hq b
  have d := (Cost.small hq (by decide : 3 ≤ 12)).mul E
  have j := (Cost.small hq (by decide : 11 ≤ 12)).mul (step_bound q)
  exact ⟨(p.mul E).up (by omega),(r.mul (d.add (j.up (by omega)) hq)).up (by omega)⟩

def binaryLength (q : ℕ) := 2^(25*q*2^q)

theorem cost_binary (h : Cost q x (25*2^q)) : x ≤ binaryLength q := by
  rw [Cost,← pow_mul,← Nat.mul_assoc,Nat.mul_comm q 25] at h
  exact h

theorem dirLength_bound (hq : 12 ≤ q) : dirLength q ≤ binaryLength q :=
  cost_binary (full_cost hq (mCount_le q) ((Nat.sub_le _ 2).trans (mCount_le q))).1

theorem pairLength_bound (hk : 12 ≤ k) : pairLength k ≤ binaryLength (k+2) := by
  have a : mCount k ≤ 2^(k+2) := (mCount_le k).trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact cost_binary (full_cost (by omega : 12 ≤ k+2) a ((Nat.sub_le _ 2).trans a)).2

end
end WSA
