import WSA.Factors.Basis

/-! The diagonal blocks of the rational action on two summands. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Factors

open Matrix LinearMap
variable {V W : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]

theorem triangular (A : Module.End ℚ (V × W)) (B : Module.End ℚ V) (D : Module.End ℚ W)
    (left : ∀ x, A (x,0) = (B x,0)) (right : ∀ y, (A (0,y)).2 = D y) :
    chi A = chi B * chi D := by
  let b := Module.finBasis ℚ V
  let c := Module.finBasis ℚ W
  let R := Matrix.of fun i j => b.repr (A (0,c j)).1 i
  rw [← matrix A (b.prod c),← matrix B b,← matrix D c,
    ← charpoly_fromBlocks_zero₂₁ _ R]
  congr 1
  ext (i | i) (j | j) <;> simp [toMatrix_apply,left,right,R]

omit [FiniteDimensional ℚ V] in
theorem split (U : Submodule ℚ V) :
    ∃ e : (U × (V ⧸ U)) ≃ₗ[ℚ] V, (∀ x, e (x,0) = (x : V)) ∧ ∀ z, U.mkQ (e z) = z.2 := by
  obtain ⟨R,h⟩ := U.exists_isCompl
  let c := U.quotientEquivOfIsCompl R h
  let e := ((LinearEquiv.refl ℚ U).prodCongr c).trans (U.prodEquivOfIsCompl R h)
  refine ⟨e,fun x => ?_,fun ⟨x,y⟩ => ?_⟩
  · change (x : V) + ((c 0) : V) = x
    rw [map_zero,Submodule.coe_zero,add_zero]
  · change U.mkQ ((x : V) + ((c y) : V)) = y
    rw [map_add,Submodule.mkQ_apply,Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero U).mpr x.property,zero_add]
    exact c.symm_apply_apply y

theorem divide (A : Module.End ℚ V) (U : Submodule ℚ V)
    (h : ∀ x ∈ U, A x ∈ U) :
    chi A = chi (A.restrict h) * chi (U.mapQ U A (fun {x} => h x)) := by
  obtain ⟨e,l,r⟩ := split U
  let S := e.symm.conj A
  have E (z) : e (S z) = A (e z) := e.apply_symm_apply _
  rw [← intertwine S A e E]
  apply triangular
  · intro x
    apply e.injective
    rw [E,l,l,LinearMap.restrict_coe_apply]
  · intro y
    rw [← r (S (0,y)),E]
    conv_rhs => rw [← show U.mkQ (e (0,y)) = y from r (0,y)]
    rfl

end Factors

end
end WSA
