import WSA.Gap
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! The maximum over all words and equivalence to an arbitrary real polynomial majorant. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

open Polynomial Finset
variable {Q : Type} [Fintype Q] {A : ReversalCore.NFA Q} {v u : Word}

def ambiguity (A : ReversalCore.NFA Q) (L : ℕ) :=
  univ.sup fun x : Fin L → Bool => Fintype.card (Accepting A (List.ofFn x))

theorem ambiguity_le {L z : ℕ} : ambiguity A L ≤ z ↔
    ∀ w : Word, w.length = L → acceptCount A w ≤ z := by
  rw [ambiguity,Finset.sup_le_iff]
  constructor
  · intro h w a
    subst L
    have t := h w.get (mem_univ _)
    simpa [card_accepting] using t
  · intro h x _
    rw [card_accepting]
    exact h _ (List.length_ofFn (f := x))

theorem count_le (A : ReversalCore.NFA Q) (w : Word) :
    acceptCount A w ≤ ambiguity A w.length := (ambiguity_le.mp le_rfl) w rfl

theorem ambiguity_attained (A : ReversalCore.NFA Q) (L : ℕ) :
    ∃ w : Word, w.length = L ∧ Fintype.card (Accepting A w) = ambiguity A L := by
  obtain ⟨x,_,e⟩ := Finset.exists_mem_eq_sup
    (univ : Finset (Fin L → Bool)) univ_nonempty
    (fun x => Fintype.card (Accepting A (List.ofFn x)))
  exact ⟨_,List.length_ofFn,e.symm⟩

/-- An arbitrary real polynomial may have negative coefficients. -/
theorem polynomial_upper (P : Polynomial ℝ) :
    ∃ C d : ℕ, ∀ n : ℕ, P.eval (n : ℝ) ≤ (C : ℝ) * (n+1)^d := by
  induction P using Polynomial.induction_on' with
  | add P R ih jh =>
    obtain ⟨a,d,m⟩ := ih
    obtain ⟨b,e,t⟩ := jh
    refine ⟨a+b,d+e,fun n => ?_⟩
    rw [eval_add,Nat.cast_add,add_mul]
    have w : (1:ℝ) ≤ n+1 := by simp
    exact add_le_add ((m n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ w (by omega)) (Nat.cast_nonneg _)))
      ((t n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w (by omega)) (Nat.cast_nonneg _)))
  | monomial d a =>
    refine ⟨⌈a⌉₊,d,fun n => ?_⟩
    rw [eval_monomial]
    exact mul_le_mul (Nat.le_ceil _) (pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) _)
      (by positivity) (Nat.cast_nonneg _)

def PolynomialAmbiguity (A : ReversalCore.NFA Q) : Prop :=
  ∃ P : Polynomial ℝ, ∀ L : ℕ, (ambiguity A L : ℝ) ≤ P.eval (L : ℝ)

theorem polynomial_ambiguity : PolynomialAmbiguity A ↔ Poly A := by
  constructor
  · rintro ⟨P,h⟩
    obtain ⟨a,d,t⟩ := polynomial_upper P
    refine ⟨a,d,fun w => ?_⟩
    exact (count_le A w).trans (by exact_mod_cast (h w.length).trans (t w.length))
  · rintro ⟨a,d,h⟩
    refine ⟨C (a : ℝ) * (X+1)^d,fun n => ?_⟩
    have v : ambiguity A n ≤ a * (n+1)^d := ambiguity_le.mpr fun w u => u ▸ h w
    simp only [eval_mul,eval_C,eval_pow,eval_add,eval_X,eval_one]
    exact_mod_cast v

theorem exponential_ambiguity (h : ¬ PolynomialAmbiguity A) :
    ∃ a b : ℕ, 0 < b ∧ ∀ j : ℕ, 2^j ≤ ambiguity A (a+j*b) := by
  obtain ⟨u,v,w,p,e⟩ := growth_dichotomy (mt polynomial_ambiguity.mpr h)
  refine ⟨u.length+v.length,w.length,p,fun j => ?_⟩
  have m := (e j).trans (count_le _ _)
  rw [List.length_append,List.length_append,len_copies,
    show u.length+j*w.length+v.length = u.length+v.length+j*w.length by omega] at m
  exact m

theorem exponential_iff : ¬ PolynomialAmbiguity A ↔
    ∃ a b : ℕ, 0 < b ∧ ∀ j : ℕ, 2^j ≤ ambiguity A (a+j*b) := by
  refine ⟨exponential_ambiguity,?_⟩
  rintro ⟨a,b,_,g⟩ h
  obtain ⟨C,d,t⟩ := polynomial_ambiguity.mp h
  obtain ⟨j,l⟩ := beats_poly C d (a+1) b
  apply not_lt_of_ge ((g j).trans (ambiguity_le.mpr ?_)) l
  intro w e
  simpa only [e,show a+j*b+1 = a+1+j*b by omega] using t w

theorem polynomial_minimum (ne : u ≠ v) :
    IsLeast {k : ℕ | ∃ (R : Type) (_inst : Fintype R) (B : ReversalCore.NFA R),
      Fintype.card R = k ∧ PolynomialAmbiguity B ∧ B.separates u v} (p u v) := by
  constructor
  · obtain ⟨B,h,e⟩ := (p_spec ne).attained
    exact ⟨Fin (p u v),inferInstance,B,Fintype.card_fin _,polynomial_ambiguity.mpr h,e⟩
  · rintro k ⟨R,t,B,rfl,h,e⟩
    exact (polynomial_ambiguity.mp h).p_le e

theorem unrestricted_minimum (ne : u ≠ v) :
    IsLeast {k : ℕ | ∃ (R : Type) (_inst : Fintype R) (B : ReversalCore.NFA R),
      Fintype.card R = k ∧ B.separates u v} (d u v) := by
  constructor
  · obtain ⟨m,l,B,h⟩ := (d_spec ne).1
    exact ⟨Fin m,inferInstance,B,(Fintype.card_fin _).trans
      (le_antisymm l (d_le ⟨m,le_rfl,B,h⟩)),h⟩
  · rintro k ⟨R,t,B,rfl,h⟩
    exact d_le (nfa_bound B h)

end
end WSA
