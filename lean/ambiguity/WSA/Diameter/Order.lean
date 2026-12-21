import WSA.Variation.Powering
import Mathlib.GroupTheory.OrderOfElement

/-! An elementary common bound on individual permutation orders. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Diameter

variable {Q : Type} [Fintype Q] {g : Perm Q} {x : Q} {e n b r : ℕ}

omit [Fintype Q] in
theorem fixed_iff (g : Perm Q) (x : Q) (e : ℕ) :
    (g^e) x = x ↔ Function.minimalPeriod g x ∣ e := by
  rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd,Perm.coe_pow]
  rfl

omit [Fintype Q] in
theorem period_order (g : Perm Q) (x : Q) : Function.minimalPeriod g x ∣ orderOf g :=
  (fixed_iff _ _ _).mp (by rw [pow_orderOf_eq_one]; rfl)

theorem covered (cap : Fintype.card Q ≤ n) {S : Finset Q} (s : Covers g S) :
    ∃ d : ℕ, 0 < d ∧ d ≤ n^S.card ∧ g^d = 1 := by
  let f x := Function.minimalPeriod g x
  refine ⟨∏ x ∈ S, f x,prod_pos (fun i _ => period_pos g i),?_,?_⟩
  · have l : ∀ i ∈ S, f i ≤ n := fun i _ => Function.minimalPeriod_le_card.trans cap
    exact (prod_le_prod (fun _ _ => Nat.zero_le _) l).trans_eq (prod_const _)
  · ext x
    by_cases v : g x = x
    · exact Perm.pow_apply_eq_self_of_apply_eq_self v _
    obtain ⟨y,h,u⟩ := s x v
    exact (fixed_iff _ _ _).mpr ((period_eq u).symm ▸ (dvd_prod_of_mem f h))

theorem log_cost (p : 0 < b) (sz : n*r ≤ b^2) : r * (n/b) ≤ b := by
  apply Nat.le_of_mul_le_mul_right _ p
  rw [mul_assoc]
  have s := Nat.mul_le_mul_left r (Nat.div_mul_le_self n b)
  rw [mul_comm r n] at s
  exact s.trans (by rwa [← sq])

theorem order_bound (g : Perm Q) (nn : 0 < n) (cap : Fintype.card Q ≤ n)
    (scale : n ≤ 2^r) (pr : 0 < r) (p : 0 < b) (sz : n*r ≤ b^2) :
    orderOf g ≤ 2^(27*b) := by
  have sm := (Nat.le_mul_of_pos_right _ pr).trans sz
  have h := cutoff_flattens p sm Q cap g
  obtain ⟨S,u,f⟩ := h.2
  obtain ⟨d,pos,l,eq⟩ := covered cap f
  have L : d ≤ 2^b := by
    refine (l.trans (Nat.pow_le_pow_left scale _)).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul_left r u).trans (log_cost p sz))
  rw [← pow_mul] at eq
  have Z : 0 < Cutoff.power n b := nn.trans_le (Cutoff.power_ge _ _)
  have D := Nat.le_of_dvd (Nat.mul_pos Z pos) (orderOf_dvd_of_pow_eq_one eq)
  refine (D.trans (Nat.mul_le_mul (Cutoff.power_le p sm) L)).trans_eq ?_
  rw [← pow_add,show 26*b+b = 27*b by omega]

end Diameter

end
end WSA
