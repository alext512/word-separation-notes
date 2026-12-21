import WSA.Mean.Extension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Algebra.Spectrum.Basic

/-! Bounds on the complex spectrum and spectral radius of the rational mean. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Mean

open Matrix Function ReversalCore Cycles
variable {Q : Type} [Fintype Q] [DecidableEq Q] {M : Matrix Q Q ℚ} {T : Tab Q}
    {P : Perm Q} {z : ℂ} {x : Q → ℂ}

theorem eig_iff {A : Matrix Q Q ℂ} :
    z ∈ spectrum ℂ A ↔ ∃ x : Q → ℂ, x ≠ 0 ∧ A *ᵥ x = z • x := by
  rw [spectrum.mem_iff,Algebra.algebraMap_eq_smul_one,← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro h
    unfold Function.Injective at h
    push_neg at h
    obtain ⟨x,y,t,ne⟩ := h
    have e : (z • (1 : Matrix Q Q ℂ)-A) *ᵥ (x-y) = 0 := by
      rw [mulVec_sub,t,sub_self]
    rw [sub_mulVec,smul_mulVec_assoc,one_mulVec,sub_eq_zero] at e
    exact ⟨x-y,sub_ne_zero.mpr ne,e.symm⟩
  · rintro ⟨x,nz,h⟩ a
    apply nz
    apply a
    rw [sub_mulVec,smul_mulVec_assoc,one_mulVec,h,sub_self,mulVec_zero]

theorem eigen_power (a : liftMatrix ℂ M *ᵥ x = z • x) (k : ℕ) :
    liftMatrix ℂ (M^k) *ᵥ x = z^k • x := by
  have v : (liftMatrix ℂ M)^k *ᵥ x = z^k • x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,a,smul_smul,pow_succ]
  simpa only [liftMatrix,map_pow] using v

theorem Good.eigen_le (h : Good M) (nz : x ≠ 0)
    (a : liftMatrix ℂ M *ᵥ x = z • x) : ‖z‖ ≤ 1 := by
  obtain ⟨i,p⟩ := Function.ne_iff.mp nz
  have pos : 0 < ‖x i‖ := norm_pos_iff.mpr p
  by_contra! e
  obtain ⟨k,g⟩ := pow_unbounded_of_one_lt ((∑ j, ‖x j‖) / ‖x i‖) e
  apply not_le_of_gt ((div_lt_iff₀ pos).mp g)
  rw [← norm_pow,← norm_mul,← smul_eq_mul,← Pi.smul_apply,← eigen_power a]
  change ‖∑ j, ((M^k) i j : ℂ) * x j‖ ≤ _
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  have l : (0:ℝ) ≤ ((M^k) i j : ℝ) := by exact_mod_cast power_nonneg h.nn k i j
  rw [← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg l]
  exact_mod_cast h.bound k i j

def normSpectrum (M : Matrix Q Q ℚ) : Set ℝ :=
  insert 0 ((fun z : ℂ => ‖z‖) '' (spectrum ℂ (liftMatrix ℂ M)))

def radius (M : Matrix Q Q ℚ) := sSup (normSpectrum M)

theorem Good.top (h : Good M) : ∀ a ∈ normSpectrum M, a ≤ 1 := by
  rintro a (rfl|⟨z,t,rfl⟩)
  · exact zero_le_one
  obtain ⟨x,nz,g⟩ := eig_iff.mp t
  exact h.eigen_le nz g

theorem Good.radius_le (h : Good M) : radius M ≤ 1 :=
  csSup_le ⟨0,Or.inl rfl⟩ h.top

theorem radius_one (s : Spins T P) (e : EU T) (c : CompletePaths T) :
    radius (step T P) = 1 := by
  have h := mean_good s e
  have u : (1:ℂ) ∈ spectrum ℂ (liftMatrix ℂ (step T P)) := by
    rw [spectrum.mem_iff,map_one,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,
      show 1 - liftMatrix ℂ (step T P) = liftMatrix ℂ (1-step T P) by
        unfold liftMatrix; rw [map_sub,map_one],lift_det,singular s e c]
    simp
  exact le_antisymm h.radius_le (le_csSup ⟨1,fun _ => h.top _⟩
    (Or.inr ⟨1,u,norm_one⟩ : (1:ℝ) ∈ normSpectrum (step T P)))

end Mean

end
end WSA
