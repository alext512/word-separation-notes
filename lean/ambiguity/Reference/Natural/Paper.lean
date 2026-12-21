import Reference.Natural.Ratio
import WSA.Mean.Transfer
import WSA.Published

/-! The two headline assertions of frozen V1. The underlying quantifiers for machines and
the endpoint equality before taking minima are recorded independently. -/
namespace WSA
open ReversalCore Filter Real
open scoped Classical
noncomputable section

namespace Paper

theorem costs {v u : Word} (h : v ≠ u) :
    IsLeast {k : ℕ | ∃ (R : Type) (_ : Fintype R) (B : ReversalCore.NFA R),
      Fintype.card R = k ∧ B.separates v u} (d v u) ∧
    IsLeast {k : ℕ | ∃ (R : Type) (_ : Fintype R) (B : ReversalCore.NFA R),
      Fintype.card R = k ∧ PolynomialAmbiguity B ∧ B.separates v u} (p v u) :=
  ⟨unrestricted_minimum h,polynomial_minimum h⟩

theorem endpoints :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ L ≥ N, ∃ v u,
      PairAt L v u ∧ PolyEq ⌊c * (log L)^2 / log (log L)⌋₊ v u ∧
      c * (log L)^2 / log (log L) < (min (p v u) (p u v) : ℝ) := by
  obtain ⟨c,pos,g⟩ := Mean.floor_bound Natural.via_comparison
  exact ⟨c,pos,eventually_atTop.1 g⟩

theorem one :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ L ≥ N, ∃ v u,
      PairAt L v u ∧ c * (log L)^2 / log (log L) ≤ (min (p v u) (p u v) : ℝ) := by
  obtain ⟨c,pos,N,g⟩ := endpoints
  refine ⟨c,pos,N,fun L h => ?_⟩
  obtain ⟨v,u,a,_,b⟩ := g L h
  exact ⟨v,u,a,b.le⟩

end Paper

/-- K is independent of the requested accuracy and the two pairs may differ.
The threshold in q is independent of L. -/
theorem paper :
    (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ L ≥ N, ∃ v u,
      PairAt L v u ∧ c * (log L)^2 / log (log L) ≤ (min (p v u) (p u v) : ℝ)) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∃ q₀ : ℕ, ∀ q ≥ q₀, ∀ L : ℕ,
      Real.exp (K*q*2^q) ≤ L →
      (∃ v u, PairAt L v u ∧ d v u = q ∧ (1-ε)*2^q ≤ (p v u : ℝ)) ∧
      (∃ v u, PairAt L v u ∧ Shared q v u ∧ max (d v u) (d u v) ≤ q ∧
        (1-ε)*2^(q-2) ≤ (min (p v u) (p u v) : ℝ))) :=
  ⟨Paper.one,Paper.two⟩

end
end WSA
