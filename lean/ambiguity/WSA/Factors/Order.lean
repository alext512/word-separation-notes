import WSA.Factors.Basis

/-! A finite-order rational action killed by a power of X−1 is the identity. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Factors

open Matrix LinearMap Polynomial

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {m d : ℕ} {S : Module.End ℚ V}

theorem cayley (S : Module.End ℚ V) : aeval S (chi S) = 0 := by
  let e := toMatrixAlgEquiv (Module.finBasis ℚ V)
  apply e.injective
  rw [← aeval_algHom_apply,map_zero]
  exact Matrix.aeval_self_charpoly (e S)

theorem one_only (h : chi S ∣ (X-1)^m) (period : S^d = 1) (pos : 0 < d) : S = 1 := by
  let p := ∑ j ∈ Finset.range d, (X : ℚ[X])^j
  have cop : IsCoprime ((X : ℚ[X])-1) p := by
    have nd : ¬ (X - C 1) ∣ p := by
      rw [dvd_iff_isRoot,IsRoot]
      simp [p,eval_finset_sum,pos.ne']
    simpa using (irreducible_X_sub_C 1).coprime_iff_not_dvd.mpr nd
  obtain ⟨a,b,e⟩ := cop.pow_left (m := m)
  have hc : aeval S ((X-1 : ℚ[X])^m) = 0 := by
    obtain ⟨r,k⟩ := h
    rw [k,map_mul,cayley,zero_mul]
  have z : a * (X-1)^m * (X-1) + b * (X^d-1) = X-1 := by
    rw [← geom_sum_mul,← mul_assoc,← add_mul,e,one_mul]
  have g := congrArg (aeval S) z
  rw [map_add,map_mul,map_mul,hc,mul_zero,zero_mul,zero_add,map_mul,map_sub,
    map_pow,aeval_X,map_one,period,sub_self,mul_zero,map_sub,aeval_X,map_one] at g
  exact sub_eq_zero.mp g.symm

end Factors

end
end WSA
