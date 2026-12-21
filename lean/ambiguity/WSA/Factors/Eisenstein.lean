import WSA.Factors.Cycle

/-! The prime-cycle factor by the translated Eisenstein argument over the integers. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Factors

open Polynomial

variable {p n : ℕ} [hp : Fact p.Prime] {F A B : ℤ[X]}

theorem reduction :
    (cyclotomic p ℤ).map (Int.castRingHom (ZMod p)) = (X-1)^(p-1) := by
  have hn : (X-1 : (ZMod p)[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ZMod p)
  apply mul_right_cancel₀ hn
  rw [map_cyclotomic,cyclotomic_prime_mul_X_sub_one,← pow_succ,
    Nat.sub_add_cancel hp.out.pos,sub_pow_char,one_pow]

theorem translated :
    ((cyclotomic p ℤ).comp (X+1)).map (Int.castRingHom (ZMod p)) = X^(p-1) := by
  rw [map_comp,reduction,pow_comp,sub_comp,X_comp,one_comp]
  simp

omit [hp : Fact p.Prime] in
theorem lift_degree (h : F.Monic) (eq : F = A*B)
    {K : Type} [Field K] (r : ℤ →+* K) (unit : IsUnit (A.map r)) : IsUnit A := by
  have nA : A ≠ 0 := left_ne_zero_of_mul (eq ▸ h.ne_zero)
  have nB : B ≠ 0 := right_ne_zero_of_mul (eq ▸ h.ne_zero)
  have m : (F.map r).natDegree = F.natDegree := h.natDegree_map r
  have n : (A.map r)*(B.map r) ≠ 0 := by
    rw [← Polynomial.map_mul,← eq]
    exact (h.map r).ne_zero
  rw [eq,Polynomial.map_mul,natDegree_mul unit.ne_zero (right_ne_zero_of_mul n),
    natDegree_eq_zero_of_isUnit unit,natDegree_mul nA nB] at m
  have l : (B.map r).natDegree ≤ B.natDegree := natDegree_map_le
  have z : A.natDegree = 0 := by omega
  have c : IsUnit (A.leadingCoeff * B.leadingCoeff) := by
    rw [← leadingCoeff_mul,← eq,h.leadingCoeff]
    exact isUnit_one
  have y := isUnit_of_mul_isUnit_left c
  rw [eq_C_of_natDegree_eq_zero z,leadingCoeff_C] at y
  rw [eq_C_of_natDegree_eq_zero z]
  exact y.map C

theorem unit_factor (h : F.Monic) (eq : F = A*B)
    (red : (F.comp (X+1)).map (Int.castRingHom (ZMod p)) = X^n)
    (u : IsUnit (A.eval 1)) : IsUnit A := by
  let r := Int.castRingHom (ZMod p)
  let a := (A.comp (X+1)).map r
  let b := (B.comp (X+1)).map r
  have e : a*b = X^n := by
    rw [eq,mul_comp,Polynomial.map_mul] at red
    exact red
  have v : IsUnit (a.eval 0) := by
    have hu := u.map r
    change IsUnit (Polynomial.eval 0 ((A.comp (X+1)).map r))
    rw [eval_map,← _root_.map_zero r,eval₂_at_apply,eval_comp]
    simpa using hu
  have cop : IsCoprime X a := by
    apply irreducible_X.coprime_iff_not_dvd.mpr
    rw [X_dvd_iff,coeff_zero_eq_eval_zero]
    exact v.ne_zero
  have u' : IsUnit a := cop.symm.pow_right.isUnit_of_dvd (show a ∣ X^n from ⟨b,e.symm⟩)
  have m : (F.comp (X+1)).Monic := h.comp (by simpa using monic_X_add_C (1:ℤ))
    (by simpa using (natDegree_X_add_C (1:ℤ)).trans_ne one_ne_zero)
  have w := lift_degree m (A := A.comp (X+1)) (B := B.comp (X+1))
    (by rw [eq,mul_comp]) r u'
  have g : (A.comp (X+1)).comp (X-1) = A := by
    rw [Polynomial.comp_assoc,add_comp,X_comp,one_comp,sub_add_cancel,comp_X]
  rw [← g]
  exact w.map (Polynomial.compRingHom (X-1 : ℤ[X]))

theorem integer_prime : Irreducible (cyclotomic p ℤ) := by
  have H := (Nat.prime_iff_prime_int.mp hp.out).irreducible
  have val : (cyclotomic p ℤ).eval 1 = (p : ℤ) := by
    rw [cyclotomic_prime,eval_finset_sum]
    simp
  rw [irreducible_iff]
  refine ⟨fun u => H.not_isUnit ?_,?_⟩
  · rw [← val]
    exact u.map (evalRingHom 1)
  · intro a b eq
    rw [eq,eval_mul] at val
    rcases (irreducible_iff.mp H).2 val.symm with h|h
    · exact Or.inl (unit_factor (cyclotomic.monic p ℤ) eq translated h)
    · exact Or.inr (unit_factor (cyclotomic.monic p ℤ) (eq.trans (mul_comm a b)) translated h)

theorem rational_prime (p : ℕ) (h : p.Prime) : Irreducible (cyclotomic p ℚ) := by
  letI : Fact p.Prime := ⟨h⟩
  rw [← map_cyclotomic p (Int.castRingHom ℚ)]
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (cyclotomic.monic p ℤ).isPrimitive).mp integer_prime

theorem geometric_prime (p : ℕ) (h : p.Prime) :
    Irreducible (∑ i ∈ Finset.range p, (X : ℚ[X])^i) := by
  letI : Fact p.Prime := ⟨h⟩
  rw [← cyclotomic_prime]
  exact rational_prime p h

end Factors

end
end WSA
