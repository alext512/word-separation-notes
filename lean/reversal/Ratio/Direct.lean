import Ratio.Floor
import Models.Costs

/-! A group-independent reduction with the original choice of degree, an
explicit exponent and the precise §2 schedule. Only the six modules through
DFA.Transfer are used from the draft. -/
namespace WordSeparation.Ratio.Floor
open ReversalCore Real
noncomputable section

def eta (C : ℝ) : ℝ := 1 / (6*(C+601000))

variable {η C x : ℝ} {n L N : ℕ}

theorem small (p : 0 < C) : 0 < eta C ∧ 6*(C+601000)*(eta C)^3 ≤ 1 := by
  have t : 1 ≤ 6*(C+601000) := by linarith
  have q : 0 < 6*(C+601000) := by linarith
  have pos : 0 < eta C := div_pos one_pos q
  have hi : eta C ≤ 1 := (div_le_iff₀ q).mpr (by linarith)
  refine ⟨pos,?_⟩
  have le : eta C ^ 3 ≤ eta C := pow_le_of_le_one pos.le hi (by decide)
  have e : 6*(C+601000)*eta C = 1 := by
    unfold eta
    rw [mul_one_div,div_self q.ne']
  exact (mul_le_mul_of_nonneg_left le q.le).trans_eq e

theorem cost (p : 0 < C) (hn : 2 ≤ n) (pl : 0 < (L:ℝ))
    (pt : 0 < log L) (w : 1 ≤ log (log L))
    (hi : log n ≤ eta C * root L) (le : log (log L) ≤ 6 * log (log n))
    (est : log (hS n) ≤ C * log n ^ 3 / log (log n)) :
    (hS n:ℝ) * exp (601000*(log n)^2) ≤ L := by
  have pn : 0 < log n := by linarith [log_lower hn]
  have z : 0 < log (log n) := by linarith
  have hh : (1:ℝ) ≤ hS n := by exact_mod_cast (hS_bounds n).1
  have hp : 0 < (hS n:ℝ) := by linarith
  have sum : 0 ≤ log (hS n) + 601000*(log n)^2 := by
    have := log_nonneg hh
    positivity
  have a := (le_div_iff₀ z).mp est
  have b := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos pn) (sq_nonneg (log n))
  have g : (log (hS n)+601000*(log n)^2) * log (log n) ≤ (C+601000)*(log n)^3 := by
    linarith [sq_nonneg (log n)]
  have f := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pn.le hi 3)
    (show 0 ≤ C+601000 by linarith)
  rw [mul_pow,cube pt w] at f
  have j := mul_le_mul_of_nonneg_right (small p).2
    (mul_nonneg pt.le (by linarith : 0 ≤ log (log L)))
  rw [← log_le_log_iff (by positivity) pl,log_mul hp.ne' (exp_pos _).ne',log_exp]
  apply le_of_mul_le_mul_right _ (by linarith : 0 < log (log L))
  have s := mul_le_mul_of_nonneg_left le sum
  linarith

def Estimate (C : ℝ) (N : ℕ) : Prop :=
  ∀ n : ℕ, N ≤ n → log (hS n) ≤ C * log n ^ 3 / log (log n)

/-- At the manuscript's exact degree, the reader and both NFA orders
give the desired exponential rate on one balanced pair. -/
theorem selected (p : 0 < C) (h : Estimate C N) :
    ∃ B : ℕ, ∀ L ≥ B,
      let n := degree (eta C) L
      let z := exp (eta C / 4 * root L)
      2 ≤ n ∧ N ≤ n ∧ (hS n:ℝ)*exp (601000*(log n)^2) ≤ L ∧
      ∃ (u v : Word) (D R d e : ℕ), Witness n (states n) L u v ∧
        IsD u v D ∧ IsD u.reverse v.reverse R ∧ IsN u v d ∧ IsN v u e ∧
        z < (D:ℝ)/R ∧ z < (D:ℝ)/d ∧ z < (D:ℝ)/e ∧ (D:ℝ)/d ≤ H L := by
  obtain ⟨B,hB⟩ := large_degree (small p).1 N
  refine ⟨B,fun L hL => ?_⟩
  obtain ⟨pl,pt,w,hn,lo,hi,le,b⟩ := hB L hL
  let n := degree (eta C) L
  have room := cost p hn pl pt w hi le (h n lo)
  obtain ⟨u,v,yes⟩ := transfer_with_rounds hn room
  obtain ⟨D,d,R,i,j,k,f,r,s,_⟩ := yes.costs
  obtain ⟨_,e,_,_,l,_,_,_,t,_⟩ := yes.swap.costs
  have cmp (q : ℕ) (pq : 0 < q) (m : q ≤ states n) :
      exp (eta C / 4 * root L) < (D:ℝ)/q := by
    rw [lt_div_iff₀ (by exact_mod_cast pq : 0 < (q:ℝ)),
      show eta C / 4 * root L = eta C * root L / 4 by ring]
    exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (by exact_mod_cast m)
      (exp_pos _).le).trans b) (by exact_mod_cast f)
  obtain ⟨A,_⟩ := k.attained
  have pr : 0 < R := Nat.lt_of_le_of_lt (Nat.zero_le _) A.start.isLt
  have pos : 0 < L := by exact_mod_cast pl
  exact ⟨hn,lo,room,u,v,D,R,d,e,yes,i,k,j,l,cmp _ pr r,cmp _ j.positive s,
    cmp _ l.positive t,(H_spec pos).2 u v D d yes.left yes.right yes.distinct i j⟩

theorem direct (p : 0 < C) (h : Estimate C N) :
    0 < eta C / 4 ∧ ∃ B : ℕ, ∀ L ≥ B,
      exp (eta C / 4 * (log L * log (log L)) ^ (1/3:ℝ)) < H L := by
  obtain ⟨B,hB⟩ := selected p h
  refine ⟨div_pos (small p).1 (by norm_num),B,fun L hl => ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,b,_,a⟩ := hB L hl
  exact b.trans_le a

end
end WordSeparation.Ratio.Floor
