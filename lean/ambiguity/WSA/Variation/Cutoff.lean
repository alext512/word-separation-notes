import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import WSA.Paths

/-! An elementary primorial and small-factorial substitute for the product of prime powers. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Cutoff
variable {q b d p k : ℕ}

def root (b : ℕ) := Nat.sqrt b + 1

def common (b : ℕ) := (primorial b * (root b).factorial)^4

def power (q b : ℕ) := q * common b

theorem root_pos (b : ℕ) : 0 < root b := Nat.succ_pos _

theorem root_upper (hb : 1 ≤ b) : root b ^2 ≤ 4*b := by
  unfold root
  nlinarith [Nat.sqrt_le b,Nat.sqrt_le_self b]

theorem root_lower (b : ℕ) : b < root b ^ 2 := Nat.lt_succ_sqrt' b

theorem power_le (hb : 1 ≤ b) (h : q ≤ b^2) : power q b ≤ 2^(26*b) := by
  have a : (root b).factorial ≤ 2^(4*b) := by
    calc
      _ ≤ root b ^ root b := Nat.factorial_le_pow _
      _ ≤ (2^root b)^root b := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
      _ = 2^(root b ^ 2) := by rw [← pow_mul,sq]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (root_upper hb)
  have m : q ≤ (2^b)^2 := h.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  have z := Nat.mul_le_mul m (Nat.pow_le_pow_left (Nat.mul_le_mul (primorial_le_4_pow b) a) 4)
  refine z.trans ?_
  rw [show (4:ℕ) = 2^2 from rfl,← pow_mul,← pow_mul,← pow_add,← pow_mul,← pow_add]
  exact le_of_eq (by congr 1; ring)

theorem power_ge (q b : ℕ) : q ≤ power q b :=
  Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (primorial_pos b) (Nat.factorial_pos _)) _)

theorem prime_dvd (p0 : p.Prime) (l : p ≤ b) : p ∣ primorial b := by
  unfold primorial
  exact Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le l),p0⟩)

theorem small_power (p0 : p.Prime) (l : p ≤ b) (u : p^k ≤ b^2) : p^k ∣ common b := by
  let a := Nat.log p (root b)
  have v : p^a ∣ (root b).factorial :=
    Nat.dvd_factorial (pow_pos p0.pos _) (Nat.pow_log_le_self _ (root_pos b).ne')
  have g : p^(a+1) ∣ primorial b * (root b).factorial := by
    rw [pow_succ']
    exact mul_dvd_mul (prime_dvd p0 l) v
  have z : k ≤ (a+1)*4 := by
    have r : root b ≤ p^(a+1) := (Nat.lt_pow_succ_log_self p0.one_lt _).le
    have size : b^2 ≤ p^((a+1)*4) := by
      rw [pow_mul]
      exact ((Nat.pow_le_pow_left (root_lower b).le 2).trans_eq
        (show (root b ^2)^2 = root b ^4 from (pow_mul _ 2 2).symm)).trans
        (Nat.pow_le_pow_left r _)
    by_contra! h
    exact not_le_of_gt (Nat.pow_lt_pow_right p0.one_lt h) (u.trans size)
  exact (pow_dvd_pow p z).trans (by rw [pow_mul]; exact pow_dvd_pow_of_dvd g _)

theorem smooth (d0 : 0 < d) (size : d ≤ b^2) (h : ∀ p : ℕ, p.Prime → p ∣ d → p ≤ b) :
    d ∣ common b := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k g a
  rcases Nat.eq_zero_or_pos k with rfl|z
  · simp
  exact small_power g (h p g ((dvd_pow_self p z.ne').trans a))
    ((Nat.le_of_dvd d0 a).trans size)

theorem remainder (d0 : 0 < d) (size : d ≤ q) (h : q ≤ b^2) (n : ¬ d ∣ power q b) :
    ∃ p : ℕ, p.Prime ∧ b < p ∧ d ∣ power q b * p := by
  have v : ¬ ∀ p : ℕ, p.Prime → p ∣ d → p ≤ b :=
    fun a => n ((smooth d0 (size.trans h) a).trans (dvd_mul_left _ _))
  push_neg at v
  obtain ⟨p,hp,r,k⟩ := v
  obtain ⟨m,rfl⟩ := r
  have m0 : 0 < m := Nat.pos_of_mul_pos_left d0
  have mb : m ≤ b := by
    by_contra! z
    have g := Nat.mul_lt_mul_of_lt_of_lt k z
    exact not_le_of_gt g (by simpa only [sq] using size.trans h)
  have a := smooth m0 (mb.trans (by nlinarith : b ≤ b^2))
    (fun u _ y => (Nat.le_of_dvd m0 y).trans mb)
  refine ⟨p,hp,k,?_⟩
  rw [mul_comm p]
  exact mul_dvd_mul (a.trans (show common b ∣ power q b from dvd_mul_left _ _)) (dvd_refl p)

end Cutoff

end
end WSA
