import WSA.Variation.IdentityBound
import Mathlib.Data.Nat.GCD.BigOperators

/-! The prime power product with the least extra power of two in frozen V1 §8. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace PrimePower
open Finset
variable {q b d p : ℕ}

def primes (b : ℕ) := (range (b+1)).filter Nat.Prime

theorem mem {p b : ℕ} : p ∈ primes b ↔ p.Prime ∧ p ≤ b := by
  simp [primes,Nat.lt_succ_iff,and_comm]

def base (q b : ℕ) := ∏ p ∈ primes b, p ^ Nat.log p q

theorem base_pos (q b : ℕ) : 0 < base q b :=
  Finset.prod_pos fun _ m => pow_pos (mem.mp m).1.pos _

theorem reaches (q b : ℕ) : ∃ k : ℕ, q ≤ base q b * 2^k :=
  ⟨q,Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ (base_pos q b))⟩

def extra (q b : ℕ) := Nat.find (reaches q b)

def power (q b : ℕ) := base q b * 2^extra q b

theorem minimal (q b : ℕ) : q ≤ power q b ∧
    ∀ k : ℕ, q ≤ base q b * 2^k → extra q b ≤ k :=
  ⟨Nat.find_spec (reaches q b),fun _ h => Nat.find_min' (reaches q b) h⟩

theorem largest (p0 : p.Prime) (hq : 0 < q) :
    p^Nat.log p q ≤ q ∧ ∀ k : ℕ, p^k ≤ q → k ≤ Nat.log p q :=
  ⟨Nat.pow_log_le_self _ hq.ne',fun _ => Nat.le_log_of_pow_le p0.one_lt⟩

theorem extra_le : power q b ≤ max (base q b) (2*q) := by
  unfold power
  cases h : extra q b with
  | zero => simp
  | succ k =>
    have v : base q b * 2^k < q := by
      by_contra! e
      have u := (minimal q b).2 k e
      omega
    rw [pow_succ,← mul_assoc]
    omega

theorem divides_common (hq : 0 < q) (size : q ≤ b^2) : base q b ∣ Cutoff.common b := by
  suffices ∀ S : Finset ℕ, S ⊆ primes b → (∏ i ∈ S, i^Nat.log i q) ∣ Cutoff.common b from
    this _ (Subset.refl _)
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S h ih =>
    intro s
    obtain ⟨a,t⟩ := Finset.insert_subset_iff.mp s
    obtain ⟨g,l⟩ := mem.mp a
    have cp : p.Coprime (∏ i ∈ S, i^Nat.log i q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro i m
      exact ((Nat.coprime_primes g (mem.mp (t m)).1).mpr
        (fun e => h (e ▸ m))).pow_right _
    rw [prod_insert h]
    exact (cp.pow_left _).mul_dvd_of_dvd_of_dvd
      (Cutoff.small_power g l ((largest g hq).1.trans size)) (ih t)

theorem power_le (hq : 1 ≤ q) (hb : 2 ≤ b) (size : q ≤ b^2) :
    power q b ≤ Cutoff.power q b := by
  apply extra_le.trans
  have c : 0 < Cutoff.common b :=
    pow_pos (Nat.mul_pos (primorial_pos b) (Nat.factorial_pos _)) _
  apply max_le
  · exact (Nat.le_of_dvd c (divides_common hq size)).trans (Nat.le_mul_of_pos_left _ hq)
  · have m : 2 ∣ Cutoff.common b := by
      simpa using Cutoff.small_power Nat.prime_two hb (k := 1) (by nlinarith)
    rw [mul_comm]
    exact Nat.mul_le_mul_left q (Nat.le_of_dvd c m)

theorem smooth (hd : 0 < d) (size : d ≤ q) (h : ∀ p : ℕ, p.Prime → p ∣ d → p ≤ b) :
    d ∣ power q b := by
  apply dvd_mul_of_dvd_left
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k g a
  rcases Nat.eq_zero_or_pos k with rfl|z
  · simp
  have l := h p g ((dvd_pow_self p z.ne').trans a)
  have w := (largest g (hd.trans_le size)).2 k ((Nat.le_of_dvd hd a).trans size)
  exact (pow_dvd_pow p w).trans (Finset.dvd_prod_of_mem
    (fun i => i^Nat.log i q) (mem.mpr ⟨g,l⟩))

theorem coprime (hb : 2 ≤ b) (g : p.Prime) (l : b < p) : p.Coprime (power q b) := by
  apply Nat.coprime_mul_iff_right.mpr
  constructor
  · apply Nat.coprime_prod_right_iff.mpr
    intro i m
    obtain ⟨u,t⟩ := mem.mp m
    exact ((Nat.coprime_primes g u).mpr (by omega)).pow_right _
  · exact ((Nat.coprime_primes g Nat.prime_two).mpr (by omega)).pow_right _

theorem unique_large (hd : 0 < d) (size : d ≤ q) (hb : 2 ≤ b) (h : q ≤ b^2)
    (g : p.Prime) (l : b < p) (e : p ∣ d) :
    (∀ r : ℕ, r.Prime → b < r → r ∣ d → r = p) ∧ ¬ p^2 ∣ d ∧
    d.gcd (power q b) = d/p ∧ d ∣ power q b * p := by
  obtain ⟨m,rfl⟩ := e
  have pm : 0 < m := Nat.pos_of_mul_pos_left hd
  have le : m ≤ b := by
    by_contra! a
    exact not_le_of_gt (Nat.mul_lt_mul_of_lt_of_lt l a) (by simpa only [sq] using size.trans h)
  have no : ¬ p ∣ m := fun a => not_lt_of_ge ((Nat.le_of_dvd pm a).trans le) l
  have a : m ∣ power q b := smooth pm ((Nat.le_mul_of_pos_left _ g.pos).trans size)
    (fun r _ t => (Nat.le_of_dvd pm t).trans le)
  refine ⟨?_,?_,?_,?_⟩
  · intro r hr br rd
    rcases hr.dvd_mul.mp rd with v|v
    · exact (Nat.prime_dvd_prime_iff_eq hr g).mp v
    exact False.elim (not_lt_of_ge ((Nat.le_of_dvd pm v).trans le) br)
  · rw [sq,Nat.mul_dvd_mul_iff_left g.pos]
    exact no
  · have c := coprime (q := q) hb g l
    obtain ⟨s,e⟩ := a
    rw [e,Nat.coprime_mul_iff_right] at c
    rw [e,Nat.mul_div_cancel_left _ g.pos,mul_comm p,Nat.gcd_mul_left,c.2.gcd_eq_one,mul_one]
  · rw [mul_comm p]
    exact mul_dvd_mul a (dvd_refl _)

theorem power_shape (hd : 0 < d) (size : d ≤ q) (hb : 2 ≤ b) (h : q ≤ b^2) :
    (d ∣ power q b ↔ ∀ r : ℕ, r.Prime → r ∣ d → r ≤ b) ∧
    (¬d ∣ power q b → ∃ p : ℕ, p.Prime ∧ b < p ∧ p ∣ d ∧
    (∀ r : ℕ, r.Prime → b < r → r ∣ d → r = p) ∧ ¬p^2 ∣ d ∧
    d.gcd (power q b) = d/p ∧ d ∣ power q b * p) := by
  refine ⟨⟨?_,smooth hd size⟩,?_⟩
  · intro a r g t
    by_contra! l
    exact (g.coprime_iff_not_dvd.mp (coprime hb g l)) (t.trans a)
  · intro n
    have r := mt (smooth (b := b) hd size) n
    push_neg at r
    obtain ⟨p,g,t,l⟩ := r
    exact ⟨p,g,l,t,unique_large hd size hb h g l t⟩

theorem flattens (hb : 2 ≤ b) (h : q ≤ b^2) : Flattens q (q/b) (power q b) := by
  intro Q _ card f
  apply long_cycles (by omega : 1 ≤ b) card
  intro i mov
  have n : ¬ Function.minimalPeriod f i ∣ power q b := by
    intro g
    apply mov
    have k : Function.IsPeriodicPt (f^power q b) 1 i :=
      (periodic_power f i _ 1).mpr (by simpa using g)
    exact k
  obtain ⟨p,g,l,_,_,_,_,u⟩ := (power_shape (period_pos _ _)
    (Function.minimalPeriod_le_card.trans card) hb h).2 n
  letI : Fact p.Prime := ⟨g⟩
  have r : Function.minimalPeriod (f^power q b) i = p :=
    Function.minimalPeriod_eq_prime ((periodic_power f i _ p).mpr u) mov
  rw [r]
  exact ⟨g,l⟩

theorem explicit (hq : 2 ≤ q) (large : 1 ≤ Real.log q) :
    (Real.log (power q (threshold q)) ≤ 52*sqrtScale q) ∧
    BoundThrough q ((hT q : ℝ)*Real.exp (184*sqrtScale q)) := by
  obtain ⟨_,_,a,u,_⟩ := scale_estimates hq large
  let b := threshold q
  have hb : 2 ≤ b := by change q ≤ b^2 at a; nlinarith
  have p := power_le (by omega : 1 ≤ q) hb a
  constructor
  · have z := (minimal q b).1
    apply (Real.log_le_iff_le_exp (by exact_mod_cast (show 0 < power q b by omega))).mpr
    calc
      _ ≤ (2:ℝ)^(26*b) := by exact_mod_cast p.trans (Cutoff.power_le (by omega) a)
      _ ≤ (Real.exp 1)^(26*b) := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (1:ℝ)]) _
      _ ≤ Real.exp (52*sqrtScale q) := by
        rw [← Real.exp_nat_mul,Real.exp_le_exp]
        push_cast
        unfold b
        linarith
  obtain ⟨x,y,t,d,k,r⟩ := finite_identity hq (Nat.div_le_self q b)
    (minimal q b).1 (flattens hb a)
  have v := Nat.mul_le_mul_right (q^(66*(q/b+1))) (Nat.mul_le_mul_left (hT q) p)
  exact ⟨x,y,t,d,(Nat.cast_le.mpr (k.trans v)).trans (length_exp hq large),r⟩

end PrimePower

end
end WSA
