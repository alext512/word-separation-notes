import WSA.Variation.Orbit
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! Irreducible annihilators and polynomial invariance over the rational numbers. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

open Polynomial
abbrev Space (Q : Type) := Submodule ℚ (Col Q)

variable {Q : Type} {S A : Op Q} {U : Space Q} {x y : Col Q}

def Invar (S : Op Q) (U : Space Q) := ∀ x ∈ U, S x ∈ U

theorem Invar.power (h : Invar S U) (n : ℕ) : Invar (S^n) U := by
  intro x m
  induction n with
  | zero => exact m
  | succ n ih => rw [pow_succ',Module.End.mul_apply]; exact h _ ih

theorem Invar.poly (h : Invar S U) (g : ℚ[X]) : Invar (aeval S g) U := by
  intro x m
  induction g using Polynomial.induction_on' with
  | add g u i j =>
    rw [map_add,LinearMap.add_apply]
    exact U.add_mem i j
  | monomial n a =>
    rw [aeval_monomial,Module.End.mul_apply,Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply,Module.End.one_apply]
    exact U.smul_mem a (h.power n _ m)

theorem Invar.image (h : Invar S U) (c : Commute S A) : Invar S (U.map A) := by
  intro x m
  obtain ⟨y,k,rfl⟩ := Submodule.mem_map.mp m
  exact Submodule.mem_map.mpr ⟨S y,h _ k,congrArg (fun t : Op Q => t y) c.eq.symm⟩

theorem Invar.interKer (h : Invar S U) (c : Commute S A) :
    Invar S (U ⊓ LinearMap.ker A) := by
  intro x m
  obtain ⟨v,k⟩ := Submodule.mem_inf.mp m
  refine Submodule.mem_inf.mpr ⟨h _ v,LinearMap.mem_ker.mpr ?_⟩
  rw [← Module.End.mul_apply,← c.eq,Module.End.mul_apply,LinearMap.mem_ker.mp k,map_zero]

theorem irreducible_generator {g b : ℚ[X]} (h : Invar S U) (irr : Irreducible g)
    (ann : aeval S g x = 0) (m : aeval S b x ∈ U) (nz : aeval S b x ≠ 0) : x ∈ U := by
  have cop : IsCoprime g b := by
    refine irr.coprime_iff_not_dvd.mpr ?_
    rintro ⟨r,rfl⟩
    rw [mul_comm g r,map_mul,Module.End.mul_apply,ann,map_zero] at nz
    exact nz rfl
  obtain ⟨u,v,k⟩ := cop
  have r := congrArg (fun p : ℚ[X] => aeval S p x) k
  simp only [map_add,map_mul,map_one,LinearMap.add_apply,
    Module.End.mul_apply,Module.End.one_apply,ann,map_zero,zero_add] at r
  exact r ▸ h.poly v _ m

end
end WSA
