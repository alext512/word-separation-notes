import WSA.Prime.Signs

/-! Uniform moment bounds for a balanced coloring and a sample of size between one quarter and one half. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Jordan

namespace Selection

theorem falling_bounds {n s : ℤ} (k : ℕ) (u : s ≤ n) (v : (k : ℤ) ≤ s) :
    0 < falling s k ∧ falling s k ≤ falling n k := by
  induction k generalizing n s with
  | zero => simp [falling]
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (n := n-1) (s := s-1) (by omega) (by omega)
    rw [falling,falling]
    exact ⟨mul_pos (by omega) a,mul_le_mul u b a.le (by omega)⟩

theorem second_bound {n s d c v : ℤ} (N : 16 ≤ n) (bound : n ≤ 4*s) (half : 2*s ≤ n)
    (col : d = 0 ∨ d = -1) (pos : 0 < c)
    (e : falling n 2 * (v - c*s) = falling s 2 * (c*(d^2-n))) :
    n*c ≤ 8*v ∧ v ≤ n*c := by
  have P := (falling_bounds (n := n) (s := n) 2 le_rfl (by omega)).1
  have U := (falling_bounds (n := n) (s := s) 2 (by omega) (by omega)).1
  have cap : v - c*s ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ P
    rw [e]
    have w : d^2-n ≤ 0 := by rcases col with rfl|rfl <;> nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos U.le (mul_nonpos_of_nonneg_of_nonpos pos.le w)
  have low : 0 ≤ 2*v-c*s := by
    apply nonneg_of_mul_nonneg_right _ P
    have q := mul_le_mul_of_nonneg_left (show 2*(s-1) ≤ n-1 by omega)
      (show 0 ≤ c*s*n from mul_nonneg (mul_nonneg pos.le (by omega)) (by omega))
    have r := mul_nonneg U.le (mul_nonneg pos.le (sq_nonneg d))
    simp only [falling] at P U r e ⊢
    linarith only [q,r,e]
  constructor
  · linarith only [low,mul_le_mul_of_nonneg_right bound pos.le]
  · linarith only [cap,mul_le_mul_of_nonneg_right (show s ≤ n by omega) pos.le]

theorem fourth_bound {n s d c v w : ℤ} (N : 16 ≤ n) (bound : n ≤ 4*s) (half : 2*s ≤ n)
    (col : d = 0 ∨ d = -1) (pos : 0 < c) (u : v ≤ n*c)
    (e : falling n 4 * (w - (6*s-8)*v + c*(3*s*(s-2))) =
      falling s 4 * (c*(d^4-(6*n-8)*d^2+3*n*(n-2)))) :
    w ≤ 9 * n^2 * c := by
  obtain ⟨a,b⟩ := falling_bounds (n := n) (s := s) 4 (by omega) (by omega)
  have r : d^4-(6*n-8)*d^2+3*n*(n-2) ≤ 3*n^2 := by
    rcases col with rfl|rfl <;> nlinarith
  have V : w - (6*s-8)*v + c*(3*s*(s-2)) ≤ c*(3*n^2) := by
    apply le_of_mul_le_mul_left _ (a.trans_le b)
    rw [e]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r pos.le) a.le).trans
      (mul_le_mul_of_nonneg_right b (mul_nonneg pos.le
        (mul_nonneg (by decide : (0:ℤ) ≤ 3) (sq_nonneg n))))
  have A : 0 ≤ c*(3*s*(s-2)) := mul_nonneg pos.le (mul_nonneg (by omega) (by omega))
  have B := (mul_le_mul_of_nonneg_left u (show 0 ≤ 6*s-8 by omega)).trans
    (mul_le_mul_of_nonneg_right (show 6*s-8 ≤ 6*n by omega) (mul_nonneg (by omega) pos.le))
  linarith only [A,B,V]

structure Moments {A : Type} [Fintype A] (T : A → ℤ) (n : ℤ) : Prop where
  first : ∑ i, T i ≤ 0
  second : n * Fintype.card A ≤ 8 * ∑ i, T i ^ 2
  fourth : ∑ i, T i ^ 4 ≤ 9 * n ^ 2 * Fintype.card A

variable {Q : Type} [Fintype Q] [DecidableEq Q] {W S : Finset Q} {G : Subgroup (Perm Q)}
  {f : Q → ℤ}

theorem Signed.moments (sig : Signed f) (hw : Supported G W) (h : Multi G W 4)
    (s : S ⊆ W) (N : 16 ≤ W.card) (bound : W.card ≤ 4*S.card) (half : 2*S.card ≤ W.card)
    (col : (∑ i ∈ W, f i) = 0 ∨ (∑ i ∈ W, f i) = -1) :
    Moments (fun g : G => ∑ i ∈ S, f (g.val i)) W.card := by
  have two := mean hw h.lower.lower s f
  have four := mean hw h s f
  simp_rw [Signed.second (sig.compose _),sig.second,sum_sub_distrib,sum_const,
    card_univ,nsmul_eq_mul] at two
  simp_rw [Signed.fourth (sig.compose _),sig.fourth,sum_add_distrib,sum_sub_distrib,
    sum_const,card_univ,nsmul_eq_mul,← mul_sum] at four
  have u := second_bound (s := S.card) (n := W.card) (by exact_mod_cast N) (by exact_mod_cast bound)
    (by exact_mod_cast half) col (card_pos_int G) two
  refine ⟨?_,u.1,fourth_bound (s := S.card) (n := W.card) (by exact_mod_cast N) (by exact_mod_cast bound)
    (by exact_mod_cast half) col (card_pos_int G) u.2 four⟩
  have e := mean hw h.lower.lower.lower s f
  simp only [one,falling,mul_one] at e
  apply nonpos_of_mul_nonpos_right _ (show (0:ℤ) < W.card by omega)
  rw [e]
  apply mul_nonpos_of_nonneg_of_nonpos (Int.ofNat_nonneg _)
  exact mul_nonpos_of_nonneg_of_nonpos (card_pos_int G).le (by omega)

end Selection

end Jordan

end
end WSA
