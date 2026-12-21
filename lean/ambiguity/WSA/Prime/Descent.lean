import WSA.Prime.Contacts

/-! Averaging a support inequality over the group fixing two distinguished points. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Jordan

theorem numerical_descent {m d : ℕ} (a : 4 ≤ m) (b : 2*m+98 ≤ d) :
    3 * (d*(d-1) + (d-1)*((m-1)*(m-2))) <
    d*(d-1)*m + 2*(m-4)^3 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le a
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le b
  rw [show 4+t-4 = t by omega,show 4+t-2 = t+2 by omega,show 4+t-1 = t+3 by omega,
    show 2*(4+t)+98+j-1 = 2*t+105+j by omega]
  let d := 2*(4+t)+98+j
  let L := 3 * (d*(2*t+105+j) + (2*t+105+j)*((t+3)*(t+2)))
  have e : d*(2*t+105+j)*(4+t) + 2*t^3 = L +
      (81*t^2+9941*t+(t^2+200*t+193)*j+(t+1)*j^2+9240) := by
    unfold L d
    ring
  change L < d*(2*t+105+j)*(4+t) + 2*t^3
  rw [e]
  omega

theorem descent_bound {m d a b r s c : ℕ} (large : 4 ≤ m) (room : 2*m+98 ≤ d)
    (pos : 0 < c) (left : a+2 = m) (right : b+1 = m)
    (R : 2*a ≤ m+r) (S : 2*b ≤ m+s) :
    3 * (d*(d-1)*c + (d-1)*(b*(c*a))) <
    d*(d-1)*(c*m) + r*(c*(b*(b-1))) + s*(c*(a*(a-1))) := by
  have t := Nat.mul_lt_mul_of_pos_left (numerical_descent large room) pos
  have u : m-1 = b := by omega
  have v : m-2 = a := by omega
  rw [u,v] at t
  have add (l w : ℕ) (hl : m-4 ≤ l) (hw : m-4 ≤ w-1) :
      c * (m-4)^3 ≤ l*(c*(w*(w-1))) := by
    have B := Nat.mul_le_mul hl (Nat.mul_le_mul (show m-4 ≤ w by omega) hw)
    rw [mul_left_comm l]
    apply Nat.mul_le_mul_left
    rw [pow_succ',sq]
    exact B
  linarith only [t,add r b (by omega) (by omega),add s a (by omega) (by omega)]

variable {Q : Type} [Fintype Q] [DecidableEq Q] {g f : Perm Q} {A B W : Finset Q}
  {H : Subgroup (Perm Q)} {m : ℕ}

theorem Trans.descent (tr : Trans H W) (hw : Supported H W) (two : Double H W)
    (a : A ⊆ W) (b : B ⊆ W) (u : A ⊆ g.support) (v : B ⊆ f.support)
    (sg : g.support.card = m) (sf : f.support.card = m)
    (left : A.card+2 = m) (right : B.card+1 = m)
    (large : 4 ≤ m) (room : 2*m+98 ≤ W.card) :
    ∃ k : H, 3 * (1+(A ∩ B.image k.val).card) <
      m + internal g (A ∩ B.image k.val) + internal f (B ∩ A.image (k.val⁻¹ : Perm Q)) := by
  by_contra! e
  have E := sum_le_sum (s := (univ : Finset H)) (fun k _ => e k)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_add_distrib,
    sum_const_nat (m := m) (fun _ _ => rfl),sum_const_nat (m := 1) (fun _ _ => rfl),
    card_univ,mul_one] at E
  have R := tr.contacts_inv hw two a b u
  have S := tr.contacts hw two b a v
  have U := tr.common hw a b
  have r := internal_near u
  have s := internal_near v
  rw [sg] at r
  rw [sf] at s
  have D := descent_bound large room (Fintype.card_pos : 0 < Fintype.card H) left right r s
  have T := Nat.mul_le_mul_left (W.card*(W.card-1)) E
  rw [mul_add,mul_add,R,S] at T
  have V := congrArg (fun x => (W.card-1)*x) U
  linarith only [V,D,T]

end Jordan

end
end WSA
