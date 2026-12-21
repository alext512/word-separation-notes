import WSA.Transport.Shift

/-! Costs for consecutive triples, a reference transposition and any pair of transpositions. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Transport

variable {q a b c d e i j x y m n : ℕ}

theorem overlapping (p : Short q m (cycle3 a b c)) (r : Short q n (cycle3 c d e))
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) :
    Short q (n+(n+2*m)) (cycle3 b c d) := by
  have t := p.inv.conj r
  have s (i j) (h : cycle3 a b c j = i) : (cycle3 a b c)⁻¹ i = j := by
    rw [← h,Perm.inv_apply_self]
  have u := s c b (by rw [cycle3_apply _ _ _ _ ab ac bc]; simp [Ne.symm ab])
  have v := s d d (by rw [cycle3_apply _ _ _ _ ab ac bc]; simp [da,db,dc])
  have w := s e e (by rw [cycle3_apply _ _ _ _ ab ac bc]; simp [ea,eb,ec])
  rw [u,v,w] at t
  have z := r.mul t.inv
  rw [cycle3,cycle3,mul_inv_rev,swap_inv,swap_inv,← mul_assoc,mul_swap_mul_self,
    mul_swap_eq_swap_mul (swap c d) b d,swap_apply_of_ne_of_ne bc (Ne.symm db),
    swap_apply_right] at z
  exact z

def tripleCost (q : ℕ) := 4*evenCost q q

theorem even_le (l : n ≤ q) : evenCost q n ≤ evenCost q q :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ l)) _

theorem consecutive (hq : 11 ≤ q) (lo : 6 ≤ i) (hi : i+2 < q) :
    Short q (tripleCost q) (cycle3 i (i+1) (i+2)) := by
  let n := (i-6)/2
  by_cases even : i=6+2*n
  · have g := even_three hq n (by omega)
    rw [if_neg (by omega),← even] at g
    exact g.weaken (by have := even_le (show n ≤ q by omega); unfold tripleCost; omega)
  have odd : i=6+2*n+1 := by unfold n at *; omega
  have a := even_three hq n (by omega)
  have b := even_three hq (n+1) (by omega)
  rw [if_neg (by omega)] at a
  rw [show 6+2*(n+1)=i+1 by omega,show i+1+1=i+2 by omega] at b
  rw [← odd,show 6+2*n+2=i+1 by omega] at a
  apply Short.weaken (n := evenCost q (n+1)+(evenCost q (n+1)+2*evenCost q n))
  · apply overlapping a b <;> first | omega | split_ifs <;> omega
  · have := even_le (show n ≤ q by omega)
    have := even_le (show n+1 ≤ q by omega)
    unfold tripleCost
    omega

/-- Two transpositions can be applied together whenever the corresponding
pairs can each be combined with a common reference transposition. -/
theorem cancel_swaps (p : Short q m (swap a b * swap i j))
    (r : Short q n (swap c d * swap i j)) : Short q (m+n) (swap a b * swap c d) := by
  have t := p.mul r.inv
  rwa [mul_inv_rev,swap_inv,swap_inv,← mul_assoc,mul_swap_mul_self] at t

theorem adjacent_pair (hq : 11 ≤ q) (lo : 6 ≤ i) (hi : i+1 < q) :
    Short q (i*tripleCost q) (swap i (i+1)*swap 6 7) := by
  induction i,lo using Nat.le_induction with
  | base => rw [show 6+1=7 from rfl,swap_mul_self]; exact Short.one _ _
  | succ i lo ih =>
    have a := (consecutive hq lo hi).inv
    rw [cycle3,mul_inv_rev,swap_inv,swap_inv] at a
    have g := a.mul (ih (by omega))
    rw [← mul_assoc,mul_swap_mul_self] at g
    rw [Nat.succ_mul,add_comm]
    exact g

def adjacentCost (q : ℕ) := q * tripleCost q
def pairCost (q : ℕ) := (2*q) * adjacentCost q
def doubleCost (q : ℕ) := pairCost q + pairCost q

theorem adjacent (hq : 11 ≤ q) (lo : 6 ≤ i) (hi : i+1 < q) :
    Short q (adjacentCost q) (swap i (i+1)*swap 6 7) :=
  (adjacent_pair hq lo hi).weaken (Nat.mul_le_mul_right _ (by omega))

theorem ordered_pair (hq : 11 ≤ q) (lo : 6 ≤ i) (lt : i < j) (hi : j < q) :
    Short q ((2*j)*adjacentCost q) (swap i j * swap 6 7) := by
  induction j,lt using Nat.le_induction with
  | base => exact (adjacent hq lo hi).weaken (Nat.le_mul_of_pos_left _ (by omega))
  | succ j lt ih =>
    have g := adjacent hq (i := j) (by omega) hi
    have p := cancel_swaps g (ih (by omega))
    have z := p.mul g
    rw [← mul_assoc,swap_mul_swap_mul_swap (by omega : i ≠ j) (by omega : i ≠ j+1),
      swap_comm (j+1) i] at z
    apply z.weaken
    rw [Nat.mul_succ,Nat.add_mul]
    omega

theorem anchor_pair (hq : 11 ≤ q) (a : DataSite q i) (b : DataSite q j) (ne : i ≠ j) :
    Short q (pairCost q) (swap i j * swap 6 7) := by
  rcases lt_or_gt_of_ne ne with h|h
  · exact (ordered_pair hq a.1 h b.2).weaken (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 b.2.le))
  · rw [swap_comm i j]
    exact (ordered_pair hq b.1 h a.2).weaken (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 a.2.le))

theorem two_swaps (hq : 11 ≤ q) (a : DataSite q i) (b : DataSite q j) (ne : i ≠ j)
    (c : DataSite q x) (d : DataSite q y) (diff : x ≠ y) :
    Short q (doubleCost q) (swap i j * swap x y) :=
  cancel_swaps (anchor_pair hq a b ne) (anchor_pair hq c d diff)

end Transport

end
end WSA
