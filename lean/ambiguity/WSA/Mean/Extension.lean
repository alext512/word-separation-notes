import WSA.Mean.Rank
import Mathlib.Data.Matrix.Rank

/-! The fixed eigenspace and the rank assertion over any field of characteristic zero. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Mean

open Matrix Function ReversalCore Cycles
variable {Q K : Type} [Fintype Q] [DecidableEq Q] [Field K] [CharZero K]
    {M : Matrix Q Q ℚ} {T : Tab Q} {P : Perm Q} {q t : ℕ} {r : Col Q}

def liftMatrix (K : Type) [Field K] [CharZero K] (M : Matrix Q Q ℚ) : Matrix Q Q K :=
  (Rat.castHom K).mapMatrix M

def liftCol (K : Type) [Field K] [CharZero K] (v : Col Q) (i : Q) : K := (v i : K)

theorem lift_apply (M : Matrix Q Q ℚ) (v : Col Q) :
    liftMatrix K M *ᵥ liftCol K v = liftCol K (M *ᵥ v) := by
  funext i
  change (∑ j, (M i j:K) * (v j:K)) = ((∑ j, M i j * v j:ℚ):K)
  simp

theorem lift_det (M : Matrix Q Q ℚ) :
    (liftMatrix K M).det = (M.det:K) := ((Rat.castHom K).map_det M).symm

theorem lift_force (M : Matrix Q Q ℚ) (i j : Q) (x : Q → K) :
    (liftMatrix K (force (1-M) i) *ᵥ x) j =
      ((1-liftMatrix K M) *ᵥ x) j + x i := by
  have t : x i = ∑ k : Q, if k=i then x k else 0 := by simp
  rw [t,Matrix.mulVec,Matrix.mulVec,dotProduct,dotProduct,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  change ((force (1-M) i j k : ℚ):K) * x k =
    ((1 : Matrix Q Q K) j k - (M j k:K)) * x k + _
  rw [force,Matrix.updateCol_apply]
  by_cases e : k=i
  · subst k
    simp [add_mul,Matrix.one_apply,apply_ite (fun z : ℚ => (z:K))]
  · simp [e,Matrix.one_apply,apply_ite (fun z : ℚ => (z:K))]

theorem force_injective (s : Spins T P) (e : EU T) (st : Strong T) (i : Q) :
    Function.Injective (liftMatrix K (force (1-step T P) i)).mulVec := by
  rw [Matrix.mulVec_injective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,lift_det,isUnit_iff_ne_zero]
  exact_mod_cast invertible_force s e st i

theorem fixed_space (s : Spins T P) (e : EU T) (st : Strong T) (w : Sharp T P q t r)
    (i : Q) : LinearMap.ker (Matrix.toLin' (1-liftMatrix K (step T P))) =
      Submodule.span K {liftCol K r} := by
  let A := liftMatrix K (step T P)
  let y := liftCol K r
  have k : A *ᵥ y = y := (lift_apply _ r).trans (congrArg (liftCol K) w.eigen)
  ext x
  rw [LinearMap.mem_ker,Matrix.toLin'_apply,sub_mulVec,one_mulVec,sub_eq_zero,
    Submodule.mem_span_singleton]
  change x = A *ᵥ x ↔ ∃ z, z • y = x
  constructor
  · intro l
    have u : y i ≠ 0 := by unfold y liftCol; exact_mod_cast (w.pos i).ne'
    refine ⟨x i / y i,force_injective s e st i ?_⟩
    funext j
    rw [lift_force,lift_force,sub_mulVec,sub_mulVec,one_mulVec,one_mulVec,
      mulVec_smul,show liftMatrix K (step T P) *ᵥ y = y from k,l.symm,sub_self,sub_self,
      Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ u]
  · rintro ⟨z,rfl⟩
    rw [mulVec_smul,k]

theorem rank_extension (s : Spins T P) (e : EU T) (st : Strong T) (w : Sharp T P q t r)
    (i : Q) :
    Module.finrank K (LinearMap.ker (Matrix.toLin' (1-liftMatrix K (step T P)))) = 1 ∧
    (1-liftMatrix K (step T P)).rank = Fintype.card Q - 1 := by
  have k : liftCol K r ≠ 0 := by
    intro h
    have d := congrFun h i
    change (r i:K) = 0 at d
    exact (w.pos i).ne' (by exact_mod_cast d)
  have f := (Matrix.toLin' (1-liftMatrix K (step T P))).finrank_range_add_finrank_ker
  have a : Module.finrank K (LinearMap.ker (Matrix.toLin' (1-liftMatrix K (step T P)))) = 1 :=
    by rw [fixed_space s e st w i]; exact finrank_span_singleton k
  rw [a,Module.finrank_pi] at f
  refine ⟨a,?_⟩
  change Module.finrank K (LinearMap.range (Matrix.toLin' (1-liftMatrix K (step T P)))) = _
  omega

end Mean

end
end WSA
