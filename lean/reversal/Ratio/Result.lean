import Models.Either
import Ratio.Direct
import Ratio.Witnesses
import Ratio.Estimate
import DFA.LogPaper

/-! The strongest conclusion from a single explicit classification input.
Neither the finite construction nor the elementary result imports this file. -/
namespace WordSeparation.Ratio
open ReversalCore DFA.Revision Real
universe u

theorem upstream_short (tables : DFA.Verification.Tables) : Short hS := by
  have eq : hS = DFA.hS := funext same_minimum
  rw [eq]
  exact DFA.Revision.Paper.permutation_bound tables

theorem upstream_real (tables : DFA.Verification.Tables) : IdentityEstimate := by
  obtain ⟨C,p,N,h⟩ := DFA.Revision.Paper.identity_lengths tables
  refine ⟨C,p,N,?_⟩
  intro n hn
  obtain ⟨l,m⟩ := h n hn
  rw [same_minimum]
  have small : (DFA.hS n:ℝ) ≤ exp (C * log n ^ 3 / log (log n)) :=
    le_trans (by exact_mod_cast l) m
  have pos : 0 < (DFA.hS n:ℝ) := by
    rw [← same_minimum]
    exact_mod_cast (hS_bounds n).1
  exact (Real.log_le_iff_le_exp pos).mpr small

/-- Equation (3). At each positive length H is the attained maximum in H_spec. -/
theorem strong (tables : DFA.Verification.Tables) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ L ≥ N, exp (c * (log L * log (log L))^(1/3:ℝ)) ≤ H L :=
  strong_of_short (upstream_short tables)

/-- A second route follows the real inequality in §5 literally. -/
theorem strong_via_estimate (tables : DFA.Verification.Tables) : Strong :=
  strong_of_estimate (upstream_real tables)

/-- Use the manuscript's choice n = floor(exp(η (log L log log L)^(1/3))).
The inversion here is independent of LogGain once the real bound is supplied. -/
theorem strong_floor (tables : DFA.Verification.Tables) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ L ≥ N, exp (c * (log L * log (log L))^(1/3:ℝ)) < H L := by
  obtain ⟨C,p,N,h⟩ := upstream_real tables
  exact ⟨Floor.eta C / 4,Floor.direct (N:=N) p h⟩

/-- A balanced pair from the construction achieves the rate for both directions. -/
theorem balanced (tables : DFA.Verification.Tables) : BalancedStrong :=
  balanced_of_short (upstream_short tables)

/-- The same bound with the actual maximum stated via Mathlib DFA and NFA languages. -/
theorem strong_library (tables : DFA.Verification.Tables) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ L ≥ N, ∃ z : ℝ, IsGreatest (WordSeparation.Models.ratios.{u} L) z ∧
      exp (c * (log L * log (log L))^(1/3:ℝ)) ≤ z := by
  obtain ⟨c,p,N,h⟩ := strong tables
  exact ⟨c,p,N+1,fun L hL => ⟨H L,WordSeparation.Models.greatest (by omega),h L (by omega)⟩⟩

/-- The same maximum if a separator is free to accept either member of a pair. -/
theorem strong_either (tables : DFA.Verification.Tables) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ L ≥ N, ∃ z : ℝ,
      IsGreatest (WordSeparation.Models.eitherRatios.{u} L) z ∧
      exp (c * (log L * log (log L))^(1/3:ℝ)) < z := by
  obtain ⟨c,p,N,h⟩ := strong_floor tables
  exact ⟨c,p,N+1,fun L hL => ⟨H L,WordSeparation.Models.greatest_either (by omega),h L (by omega)⟩⟩

/-- A single exponent, a single pair at each length and one common value
of the ordered and either-decision maxima. The reverse bound is on the
actual minimum, which in turn bounds both ordered NFA minima. -/
theorem synchronized (tables : DFA.Verification.Tables) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ L ≥ N,
      let n := Floor.degree (4*c) L
      let z := exp (c * (log L * log (log L))^(1/3:ℝ))
      16 ≤ n ∧ (hS n : ℝ)*exp (601000*(log n)^2) ≤ L ∧
      IsGreatest (WordSeparation.Models.ratios.{u} L) (H L) ∧
      IsGreatest (WordSeparation.Models.eitherRatios.{u} L) (H L) ∧
      ∃ (a b : List Bool) (D R d e : ℕ),
        a ≠ b ∧ a.length = L ∧ b.length = L ∧ (∀ i, a.count i = b.count i) ∧
        WordSeparation.Models.dmin.{u} a b D ∧ WordSeparation.Models.dmin.{u} a.reverse b.reverse R ∧
        WordSeparation.Models.nmin.{u} a b d ∧ WordSeparation.Models.nmin.{u} b a e ∧
        n < D ∧ R ≤ states n ∧ (states n:ℝ) ≤ 2*log n / log 2 + 74*log (log n) ∧
        log n / log 2 < (d:ℝ) ∧ log n / log 2 < (e:ℝ) ∧ d ≤ R ∧ e ≤ R ∧
        z < (D:ℝ)/R ∧ z < (D:ℝ)/d ∧ z < (D:ℝ)/e ∧
        (D:ℝ)/d ≤ H L ∧ (D:ℝ)/e ≤ H L := by
  obtain ⟨C,p,K,h⟩ := upstream_real tables
  have g : Floor.Estimate C (K+16) := fun i hi => h i (by omega)
  obtain ⟨N,r⟩ := Floor.selected p g
  refine ⟨Floor.eta C/4,div_pos (Floor.small p).1 (by norm_num),N+1,?_⟩
  intro L hL
  dsimp only
  rw [show 4*(Floor.eta C/4) = Floor.eta C by ring]
  obtain ⟨hn,lo,fit,a,b,D,R,d,e,w,A,B,E,F,dr,dd,de,hi⟩ := r L (by omega)
  have pl : 0 < L := by omega
  have h16 : 16 ≤ Floor.degree (Floor.eta C) L := by omega
  have ex := w.bounds.forward
  have gt : Floor.degree (Floor.eta C) L < D := by
    obtain ⟨M,sep⟩ := A.attained
    exact Nat.lt_of_not_ge (fun le => ex ⟨D,le,M,sep⟩)
  have he := (H_spec pl).2 b a D e w.right w.left w.distinct.symm (WordSeparation.Models.swap_cost A) F
  exact ⟨h16,fit,WordSeparation.Models.greatest pl,WordSeparation.Models.greatest_either pl,
    a,b,D,R,d,e,w.distinct,w.left,w.right,w.counts,
    WordSeparation.Models.dmin_iff.mpr A,WordSeparation.Models.dmin_iff.mpr B,
    WordSeparation.Models.nmin_iff.mpr E,WordSeparation.Models.nmin_iff.mpr F,
    gt,B.2 _ w.read,states_fine h16,lg_cost hn (w.bounds.lower d E.1),
    lg_cost hn (w.swap.bounds.lower e F.1),E.2 _ B.1.backward,F.2 _ B.1.symm.backward,
    dr,dd,de,hi,he⟩

end WordSeparation.Ratio
