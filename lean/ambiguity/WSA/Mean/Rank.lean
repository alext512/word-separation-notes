import WSA.Mean.Column
import WSA.Mean.Survival

/-! Rank, the positive one-dimensional kernel, a principal minor of size n−1, and the survival series. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Mean

open Matrix Function Cycles ReversalCore Rotation
variable {Q : Type} [Fintype Q] [DecidableEq Q] {T : Tab Q} {P : Perm Q} {q t : ℕ} {r : Col Q}

theorem mem_kernel (x : Col Q) :
    x ∈ LinearMap.ker (Matrix.toLin' (1-step T P)) ↔ step T P *ᵥ x = x := by
  rw [LinearMap.mem_ker,Matrix.toLin'_apply,sub_mulVec,one_mulVec,sub_eq_zero,eq_comm]

theorem eigenspace (s : Spins T P) (e : EU T) (st : Strong T) (w : Sharp T P q t r)
    (i : Q) : LinearMap.ker (Matrix.toLin' (1-step T P)) = Submodule.span ℚ {r} := by
  ext x
  rw [Submodule.mem_span_singleton,mem_kernel]
  constructor
  · intro a
    let b := x i / r i
    have h : step T P *ᵥ (x-b • r) = x-b • r := by
      rw [mulVec_sub,mulVec_smul,a,w.eigen]
    have z : Equation T P (Fintype.card Q) (x-b • r) 0 :=
      system_of_step s le_rfl (by intro j; rw [h,add_zero])
    have m : (x-b • r) i = 0 := by
      rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ (w.pos i).ne',sub_self]
    exact ⟨b,(sub_eq_zero.mp (z.zero s e st m).2).symm⟩
  · rintro ⟨b,rfl⟩
    rw [mulVec_smul,w.eigen]

theorem full_rank (s : Spins T P) (e : EU T) (st : Strong T) (a : CompletePaths T)
    (cy : PrimeCycles P t) (size : Fintype.card Q ≤ q) (qp : 0 < q) :
    Module.finrank ℚ (LinearMap.ker (Matrix.toLin' (1-step T P))) = 1 ∧
    Module.finrank ℚ (LinearMap.range (Matrix.toLin' (1-step T P))) = Fintype.card Q - 1 ∧
    ∃ j : Q, Fintype.card (Rest j) = Fintype.card Q - 1 ∧ 0 < (remove (1-step T P) j).det := by
  obtain ⟨j,w⟩ := sharp_column s e st a cy size qp
  let y := (denominator P : ℚ) • (1-step T P).adjugateᵀ j
  have p := w.pos j
  have nz : y ≠ 0 := fun h => (show (0:ℚ) < y j from p).ne' (congrFun h j)
  have k : Module.finrank ℚ (LinearMap.ker (Matrix.toLin' (1-step T P))) = 1 := by
    rw [eigenspace s e st w j]
    exact finrank_span_singleton nz
  have u := (Matrix.toLin' (1-step T P)).finrank_range_add_finrank_ker
  rw [Module.finrank_pi,k] at u
  refine ⟨k,by omega,j,by have := remove_card j; omega,?_⟩
  change 0 < (denominator P:ℚ) * (1-step T P).adjugate j j at p
  rw [adj_diag] at p
  exact pos_of_mul_pos_right p (Nat.cast_nonneg _)

theorem survival_series (s : Spins T P) (e : EU T) (kill : ¬ CompletePaths T)
    (cy : PrimeCycles P t) (size : Fintype.card Q ≤ q) (hq : 2 ≤ q) :
    Summable (fun k : ℕ => (survival T q k : ℝ)) ∧
    (∑' k : ℕ, (survival T q k : ℝ)) ≤ (Fintype.card Q : ℝ)^3 * (q:ℝ)^t := by
  have pos (k : ℕ) : (0:ℝ) ≤ survival T q k := by
    have a : 0 ≤ survival T q k := Draw.le_avg (fun w _ => live_nonneg T w)
    exact_mod_cast a
  have l (k : ℕ) : (∑ j ∈ range k, (survival T q j : ℝ)) ≤
      (Fintype.card Q : ℝ)^3 * (q:ℝ)^t := by
    exact_mod_cast sum_survival s e kill cy size hq k
  exact ⟨summable_of_sum_range_le pos l,Real.tsum_le_of_sum_range_le pos l⟩

end Mean

end
end WSA
