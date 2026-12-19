import Gap.Rate
import Models.Library

/-! Full ordered separation, stated using Mathlib machines on arbitrary
finite types. A nondeterministic separator can use a singleton start set. -/
namespace WordSeparation.Gap
open Models Real
universe u

theorem ordered {x y : Bits} {n : ℕ} (a : x.length = n) (b : y.length = n) (d : x ≠ y) :
    DLimit.{u} (states n) x y ∧ NLimit.{u} (states n) x y ∧
    (states n : ℝ) ≤ 68292771840 * ((n:ℝ)^(1/4:ℝ) * (log (2*(n:ℝ)+2))^(19/4:ℝ)) := by
  obtain ⟨dfa,nfa⟩ := machines a b d
  exact ⟨d_equiv.mp dfa,n_equiv.mp nfa,quantitative n⟩

/-- Equation (1) with a single absolute constant, at every length. -/
theorem separator :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x y : List Bool), x.length = n → y.length = n → x ≠ y →
      ∃ (E : Type u) (f : Fintype E) (M : _root_.DFA Bool E),
        x ∈ M.accepts ∧ y ∉ M.accepts ∧
        (@Fintype.card E f:ℝ) ≤ C * (n:ℝ)^(1/4:ℝ) * (log (2*(n:ℝ)+2))^(19/4:ℝ) := by
  refine ⟨68292771840,by norm_num,?_⟩
  intro n x y a b d
  obtain ⟨⟨E,f,p,M,l,r⟩,_,h⟩ := ordered.{u} a b d
  refine ⟨E,f,M,l,r,?_⟩
  rw [mul_assoc]
  exact le_trans (by exact_mod_cast p) h

/-- The same assertion with genuine nondeterministic acceptance. -/
theorem nseparator :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x y : List Bool), x.length = n → y.length = n → x ≠ y →
      ∃ (E : Type u) (f : Fintype E) (M : _root_.NFA Bool E) (s : E),
        M.start = {s} ∧ x ∈ M.accepts ∧ y ∉ M.accepts ∧
        (@Fintype.card E f:ℝ) ≤ C * (n:ℝ)^(1/4:ℝ) * (log (2*(n:ℝ)+2))^(19/4:ℝ) := by
  refine ⟨68292771840,by norm_num,?_⟩
  intro n x y a b d
  obtain ⟨_,⟨E,f,p,M,s,e,l,r⟩,h⟩ := ordered.{u} a b d
  refine ⟨E,f,M,s,e,l,r,?_⟩
  rw [mul_assoc]
  exact le_trans (by exact_mod_cast p) h

end WordSeparation.Gap
