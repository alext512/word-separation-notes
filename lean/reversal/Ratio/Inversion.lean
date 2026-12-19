import Ratio.Identity
import DFA.LogGain

/-! The quantitative inversion for the exact-length construction.
Use only powers of four as the degree. This leaves an entire square root
of the degree for the ratio even after allowing for the reverse reader.
The dyadic definitions and the final change of logarithm scale are from
the pinned upstream DFA.LogGain. -/
namespace WordSeparation.Ratio
open ReversalCore DFA.Revision Real

noncomputable section

def integerRatio (L : ℕ) := (maximum L).1 / (maximum L).2

theorem integer_le {L : ℕ} (p : 0 < L) : (integerRatio L:ℝ) ≤ H L := by
  have pos := (maximum_spec p).1.positive
  unfold H
  rw [le_div_iff₀ (by exact_mod_cast pos)]
  exact_mod_cast Nat.div_mul_le_self (maximum L).1 (maximum L).2

theorem short_threshold (h : Short hS) : Short lengthCost := by
  obtain ⟨C,N,h⟩ := h
  refine ⟨C+152000,N,?_⟩
  intro r hr
  obtain ⟨b,lim,cap⟩ := h r hr
  refine ⟨b+r*(149040*r+2263),?_,?_⟩
  · rw [pow_add]
    exact Nat.mul_le_mul lim (dyadic_overhead _)
  · rw [add_mul,add_mul C]
    refine Nat.add_le_add cap ?_
    have a : r*(149040*r+2263) ≤ 152000*(r+1)^2 := by nlinarith
    apply (Nat.mul_le_mul a (gain_le r)).trans
    rw [mul_assoc,← pow_succ]

/-- No monotonicity of the available lengths, or of f, is needed.
Use a degree just beyond the next power of two above f L. -/
theorem inverse {f : ℕ → ℕ} (h : Short lengthCost)
    (achieve : ∀ {k L : ℕ}, 7 ≤ k → 0 < L → lengthCost (2^(2*k)) ≤ L → 2^k ≤ f L) :
    Inverted f := by
  obtain ⟨C,N,short⟩ := h
  let B := N+7
  refine ⟨(C+3)*(C*64),lengthCost (2^(2*B))+1,?_⟩
  intro L hL
  have p : 0 < L := by omega
  let j := Nat.log 2 (f L)
  have bj : B ≤ j := Nat.le_log_of_pow_le (by decide)
    (achieve (k:=B) (by unfold B; omega) p (by omega))
  have small : L < lengthCost (2^(2*(j+1))) := by
    by_contra! h
    have low := achieve (k:=j+1) (by unfold B at bj; omega) p h
    exact (Nat.not_le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (f L))) low
  obtain ⟨b,ub,paid⟩ := short (2*(j+1)) (by unfold B at bj; omega)
  have a : Nat.log 2 L+1 ≤ b := Nat.log_lt_of_lt_pow p.ne' (small.trans_le ub)
  have cap := a.trans ((Nat.le_mul_of_pos_right b (gain_pos (2*(j+1)))).trans paid)
  apply (Nat.mul_le_mul a (gain_up cap)).trans
  rw [mul_left_comm b,mul_assoc (C+3)]
  apply Nat.mul_le_mul_left
  apply paid.trans
  rw [mul_assoc C,show (64:ℕ)=4^3 by decide,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (by unfold B at bj; omega : 2*(j+1)+1 ≤ 4*j) _)

theorem integer_strong (h : Short hS) : Inverted integerRatio :=
  inverse (short_threshold h) dyadic_cost

def Strong : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ L ≥ N, exp (c * (log L * log (log L))^(1/3:ℝ)) ≤ H L

theorem strong_of_short (h : Short hS) : Strong := by
  obtain ⟨c,pos,N,h⟩ := (integer_strong h).real_bound
  exact ⟨c,pos,N+1,fun L hL => (h L (by omega)).trans (integer_le (by omega))⟩

end
end WordSeparation.Ratio
