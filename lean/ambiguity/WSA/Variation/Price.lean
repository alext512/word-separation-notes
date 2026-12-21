import WSA.Variation.Chebyshev

/-! Chebyshev estimate for the actual prime product and its least additional power of two. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace PrimePower
open Finset Real
variable {q b p : ℕ}

theorem individual (h : p.Prime) (hq : 4 ≤ q) :
    log ((p : ℝ)^Nat.log p q) ≤ log p + if 2 ≤ Nat.log p q then log q else 0 := by
  have g : (1:ℝ) ≤ p := by exact_mod_cast h.pos
  have l := Real.log_nonneg g
  by_cases a : 2 ≤ Nat.log p q
  · rw [if_pos a]
    have m := (largest h (show 0 < q by omega)).1
    have e : (0:ℝ) < p := by linarith
    have d := Real.log_le_log (pow_pos e (Nat.log p q))
      (show (p:ℝ)^Nat.log p q ≤ q by exact_mod_cast m)
    linarith
  rw [if_neg a,add_zero,Real.log_pow]
  exact mul_le_of_le_one_left l (by exact_mod_cast (show Nat.log p q ≤ 1 by omega))

theorem base_log (hq : 4 ≤ q) (size : q ≤ b^2) : log (base q b) ≤ 26*b := by
  have every (p : ℕ) (m : p ∈ primes b) : (p : ℝ)^Nat.log p q ≠ 0 :=
    (pow_pos (Nat.cast_pos.mpr (mem.mp m).1.pos) _).ne'
  have e : log (base q b) = ∑ p ∈ primes b, log ((p:ℝ)^Nat.log p q) := by
    unfold base
    rw [Nat.cast_prod]
    simp only [Nat.cast_pow]
    exact Real.log_prod _ _ every
  rw [e]
  have u := sum_le_sum (s := primes b) (fun p h => individual (mem.mp h).1 hq)
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at u
  have l : (0:ℝ) < log q := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have a := (le_div_iff₀ l).mp (higher_count hq b)
  have x : Real.sqrt q ≤ b := (Real.sqrt_le_iff).mpr
    ⟨by positivity,by exact_mod_cast size⟩
  apply u.trans
  change _ + ((higher q b).card:ℝ) * log q ≤ _
  linarith [prime_logs b]

theorem total_log (hq : 4 ≤ q) (large : 1 ≤ log q) :
    log (power q (threshold q)) ≤ 52*sqrtScale q := by
  obtain ⟨r,l,s,k,_⟩ := scale_estimates (show 2 ≤ q by omega) large
  let b := threshold q
  have a := (minimal q b).1
  have u : (0:ℝ) < power q b := by exact_mod_cast (show 0 < power q b by omega)
  rcases le_max_iff.mp (extra_le (q := q) (b := b)) with t|t
  · have g := Real.log_le_log u (show (power q b : ℝ) ≤ base q b by exact_mod_cast t)
    exact g.trans ((base_log hq s).trans (by linarith))
  · have g := Real.log_le_log u (show (power q b : ℝ) ≤ 2*q by exact_mod_cast t)
    rw [Real.log_mul (by norm_num) (by positivity)] at g
    apply g.trans
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end PrimePower

end
end WSA
