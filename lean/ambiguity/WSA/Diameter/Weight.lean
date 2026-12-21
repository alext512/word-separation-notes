import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith

/-! A prime power that divides few of a family of bounded positive integers. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Diameter

variable {Q : Type} [Fintype Q] {a : Q → ℕ} {n L c : ℕ}

def hits (a : Q → ℕ) (u : ℕ) := univ.filter (fun x => u ∣ a x)

theorem power_hits (a : Q → ℕ) (u : ℕ) :
    u ^ (hits a u).card ∣ ∏ x, a x := by
  have t := prod_dvd_prod_of_dvd (s := hits a u) (fun _ => u) a
    (fun _ h => (mem_filter.mp h).2)
  rw [prod_const] at t
  exact t.trans (prod_dvd_prod_of_subset _ _ _ (subset_univ _))

theorem common_weight (pos : 0 < c)
    (many : ∀ p : ℕ, p.Prime → 0 < c.factorization p →
      Fintype.card Q ≤ 4 * (hits a (p ^ c.factorization p)).card) :
    c ^ Fintype.card Q ∣ (∏ x, a x) ^ 4 := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp d
  have w := (hp.pow_dvd_iff_le_factorization (pow_pos pos _).ne').mp d
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at w
  by_cases z : c.factorization p = 0
  · have h : k = 0 := by rw [z,mul_zero] at w; omega
    simp [h]
  let t := c.factorization p
  have u := many p hp (Nat.pos_of_ne_zero z)
  have f := pow_dvd_pow_of_dvd (power_hits a (p^t)) 4
  rw [← pow_mul,← pow_mul] at f
  apply dvd_trans _ f
  refine Nat.pow_dvd_pow _ (w.trans ?_)
  exact (Nat.mul_le_mul_right _ u).trans_eq (by unfold t; ac_rfl)

theorem rare (pos : ∀ x, 0 < a x) (cap : ∀ x, a x ≤ n) (non : 0 < Fintype.card Q)
    (large : n^4 < c) :
    ∃ p : ℕ, p.Prime ∧ 0 < c.factorization p ∧
      4 * (hits a (p ^ c.factorization p)).card ≤ Fintype.card Q := by
  by_contra! h
  have z := common_weight (a := a) (lt_of_le_of_lt (Nat.zero_le _) large)
    (fun p t u => (h p t u).le)
  have s := Nat.le_of_dvd (pow_pos (prod_pos (fun x _ => pos x)) _) z
  have b : ∏ x, a x ≤ n ^ Fintype.card Q := by
    refine (prod_le_prod (s := univ) (g := fun _ => n)
      (fun _ _ => Nat.zero_le _) (fun x _ => cap x)).trans_eq ?_
    rw [prod_const,card_univ]
  have r := s.trans (Nat.pow_le_pow_left b 4)
  rw [← pow_mul,mul_comm,pow_mul] at r
  exact not_le.mpr (Nat.pow_lt_pow_left large non.ne') r

theorem central_big (h : 4 ≤ L) : 2^L < Nat.centralBinom L := by
  have t := Nat.four_pow_lt_mul_centralBinom L h
  have s := Nat.lt_two_pow_self (n := L)
  by_contra! e
  have u := Nat.mul_le_mul s.le e
  rw [← mul_pow] at u
  exact not_le.mpr t u

theorem rare_prime {r : ℕ} (pos : ∀ x, 0 < a x) (cap : ∀ x, a x ≤ n)
    (non : 0 < Fintype.card Q) (scale : n ≤ 2^r) (pr : 0 < r) :
    ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ p^k ≤ 8*r ∧ 4*(hits a (p^k)).card ≤ Fintype.card Q := by
  have b := Nat.pow_le_pow_left scale 4
  rw [← pow_mul,mul_comm] at b
  obtain ⟨p,h,v,w⟩ := rare pos cap non (b.trans_lt (central_big (by omega)))
  refine ⟨p,(Nat.centralBinom (4*r)).factorization p,h,v,?_,w⟩
  rw [Nat.centralBinom_eq_two_mul_choose]
  exact (Nat.pow_factorization_choose_le (by omega)).trans (by omega)

end Diameter

end
end WSA
