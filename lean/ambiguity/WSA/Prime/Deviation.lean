import WSA.Prime.Moments

/-! An integer quartic estimate forcing a moderate negative deviation. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Jordan

namespace Selection

theorem quartic {t k D : ℤ} (pos : 0 ≤ k) (sz : k ≤ D)
    (out : -k ≤ t ∨ t ≤ -2*D) :
    D^2 * t^2 ≤ D^3*t + t^4 + 2*k*D^3 := by
  have P : 0 ≤ D := pos.trans sz
  have J := mul_nonneg pos (pow_nonneg P 3)
  rcases out with l|l
  · rcases le_total t 0 with n|n
    · have a : t^2 ≤ k*D := by
        have r := mul_le_mul (show -t ≤ k by omega) (show -t ≤ D by omega)
          (by omega) pos
        nlinarith
      have u := mul_le_mul_of_nonneg_left a (sq_nonneg D)
      have v := mul_le_mul_of_nonneg_left l (pow_nonneg P 3)
      linarith only [u,v,sq_nonneg (t^2)]
    · rcases le_total t D with u|u
      · have d := mul_le_mul_of_nonneg_left u (mul_nonneg (sq_nonneg D) n)
        linarith only [d,J,sq_nonneg (t^2)]
      · have d := mul_le_mul_of_nonneg_right (mul_le_mul u u P n) (sq_nonneg t)
        linarith only [d,J,mul_nonneg (pow_nonneg P 3) n]
  · have u : 2*D^2 ≤ t^2 := by nlinarith
    have d := mul_le_mul_of_nonneg_right u (sq_nonneg t)
    have r := mul_nonneg (sq_nonneg D) (mul_nonneg_of_nonpos_of_nonpos
        (show t ≤ 0 by omega) (show t+D ≤ 0 by omega))
    linarith only [d,r,J]

theorem Moments.deviation {A : Type} [Fintype A] [Nonempty A] {T : A → ℤ}
    {n k D : ℤ} (h : Moments T n) (pos : 0 < n) (b : 0 ≤ k) (p : 0 < D)
    (big : 256*n ≤ D^2) (small : 64*k*D ≤ n) :
    ∃ i, -2*D < T i ∧ T i < -k := by
  by_contra! no
  have sz : k ≤ D := by
    apply le_of_mul_le_mul_right _ p
    nlinarith
  have q (i) : -k ≤ T i ∨ T i ≤ -2*D := by
    specialize no i
    omega
  have r := sum_le_sum (s := univ) (fun i _ => quartic b sz (q i))
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at r
  have u := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg p.le 3) h.first
  have v := mul_le_mul_of_nonneg_left h.second (sq_nonneg D)
  have c : 0 < (Fintype.card A : ℤ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  have w := mul_le_mul_of_nonneg_right big (mul_nonneg pos.le c.le)
  have j := mul_le_mul_of_nonneg_right small (mul_nonneg (sq_nonneg D) c.le)
  have z := mul_pos (mul_pos pos pos) c
  linarith only [r,u,v,w,j,z,h.fourth]

end Selection

end Jordan

end
end WSA
