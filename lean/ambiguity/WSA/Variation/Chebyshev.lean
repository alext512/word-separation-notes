import WSA.Variation.Lambda
import WSA.Inverse

/-! Elementary estimates for first powers and the number of primes needing higher powers. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace PrimePower
open Finset Real
variable {q x : ℕ}

theorem prime_logs (x : ℕ) : ∑ p ∈ primes x, log p ≤ 2*x := by
  have every (p : ℕ) (m : p ∈ primes x) : (p : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (mem.mp m).1.pos).ne'
  have e : log (primorial x) = ∑ p ∈ primes x, log p := by
    unfold primorial
    rw [Nat.cast_prod]
    exact Real.log_prod _ _ every
  rw [← e]
  have h := Real.log_le_log (show (0:ℝ) < primorial x by exact_mod_cast primorial_pos x)
    (show (primorial x : ℝ) ≤ (4:ℝ)^x by exact_mod_cast primorial_le_4_pow x)
  rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow,Real.log_pow] at h
  have l := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  push_cast at h
  nlinarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) x)]

theorem short_primes (x : ℕ) : (primes x).card ≤ x := by
  apply le_trans _ (Finset.card_range x).le
  apply Finset.card_le_card_of_injOn (fun i : ℕ => i-1)
  · intro a ha
    obtain ⟨p,m⟩ := mem.mp ha
    have := p.pos
    exact mem_range.mpr (by omega)
  · intro a ha b hb k
    have u := (mem.mp ha).1.pos
    have v := (mem.mp hb).1.pos
    dsimp at k
    omega

theorem small (x : ℕ) :
    (primes x).filter (· ≤ Nat.sqrt x) = primes (Nat.sqrt x) := by
  ext p
  rw [mem_filter,mem,mem]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans (Nat.sqrt_le_self x)⟩,h.2⟩⟩

theorem root_log (hx : 1 ≤ x) : (Nat.sqrt x : ℝ) * log x ≤ 2*x := by
  have a : (1:ℝ) ≤ x := by exact_mod_cast hx
  have b : (Nat.sqrt x : ℝ)^2 ≤ x := by exact_mod_cast Nat.sqrt_le' x
  nlinarith [square_log a,sq_nonneg (2*(Nat.sqrt x : ℝ) - log x)]

theorem chebyshev (hx : 1 ≤ x) : ((primes x).card : ℝ) * log x ≤ 6*x := by
  have g : (∑ _p ∈ primes x, log x) ≤
      ∑ p ∈ primes x, (2 * log p + if p ≤ Nat.sqrt x then log x else 0) := by
    apply sum_le_sum
    intro p hp
    by_cases h : p ≤ Nat.sqrt x
    · have l := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (mem.mp hp).1.pos)
      rw [if_pos h]
      linarith
    have z := Nat.sqrt_lt'.mp (lt_of_not_ge h)
    have l := Real.log_le_log (show (0:ℝ) < x by exact_mod_cast hx)
      (show (x : ℝ) ≤ (p:ℝ)^2 by exact_mod_cast z.le)
    rw [if_neg h,add_zero]
    simpa [Real.log_pow] using l
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter,
    small,sum_const,nsmul_eq_mul] at g
  have m : ((primes (Nat.sqrt x)).card : ℝ) * log x ≤ 2*x :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast short_primes (Nat.sqrt x))
      (Real.log_nonneg (by exact_mod_cast hx))).trans (root_log hx)
  linarith [prime_logs x]

theorem higher_log (hq : 4 ≤ q) :
    ((primes (Nat.sqrt q)).card : ℝ) * log q ≤ 24*Nat.sqrt q := by
  let x := Nat.sqrt q
  have s : 2 ≤ x := Nat.le_sqrt'.mpr hq
  have r : q ≤ (x^2)^2 := (Nat.lt_succ_sqrt' q).le.trans
    (Nat.pow_le_pow_left (show x+1 ≤ x^2 by nlinarith) 2)
  have l := Real.log_le_log (show (0:ℝ) < q by exact_mod_cast (by omega : 0 < q))
    (show (q:ℝ) ≤ ((x:ℝ)^2)^2 by exact_mod_cast r)
  rw [Real.log_pow,Real.log_pow] at l
  push_cast at l
  have h := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) (primes x).card)
  change ((primes x).card : ℝ) * log q ≤ 24*x
  linarith [chebyshev (show 1 ≤ x by omega)]

def higher (q b : ℕ) := (primes b).filter (fun p => 2 ≤ Nat.log p q)

theorem higher_sub (q b : ℕ) (hq : 0 < q) : higher q b ⊆ primes (Nat.sqrt q) := by
  intro p h
  obtain ⟨a,t⟩ := mem_filter.mp h
  refine mem.mpr ⟨(mem.mp a).1,Nat.le_sqrt'.mpr ?_⟩
  exact (Nat.pow_le_pow_right (mem.mp a).1.pos t).trans (largest (mem.mp a).1 hq).1

theorem higher_count (hq : 4 ≤ q) (b : ℕ) :
    ((higher q b).card : ℝ) ≤ 24*Real.sqrt q / log q := by
  have u := Real.log_pos (show (1:ℝ) < q by exact_mod_cast (by omega : 1 < q))
  apply (le_div_iff₀ u).mpr
  have m := card_le_card (higher_sub q b (by omega))
  have g : (Nat.sqrt q : ℝ) ≤ Real.sqrt q :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' q)
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast m) u.le).trans
    ((higher_log hq).trans (mul_le_mul_of_nonneg_left g (by norm_num)))
end PrimePower

end
end WSA
