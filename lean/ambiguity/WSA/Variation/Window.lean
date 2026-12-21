import WSA.Variation.Polynomials
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A test on a window of consecutive powers and stabilization of monotone flags. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {Q : Type} [Fintype Q] {q a b n : ℕ} {S A : Op Q} {U : Space Q}
  {F : ℕ → Space Q} {x : Col Q} {f : Equiv.Perm Q}

theorem plateau (size : Fintype.card Q ≤ q) (h : Monotone F) :
    ∃ n ≤ q, F (n+1) = F n := by
  by_contra! e
  have grow : ∀ i ≤ q+1, i ≤ Module.finrank ℚ (F i) := by
    intro i le
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have g := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne (h (Nat.le_succ i)) (e i (by omega)).symm)
      exact lt_of_le_of_lt (ih (by omega)) g
  have bound : Module.finrank ℚ (F (q+1)) ≤ q :=
    ((F (q+1)).finrank_le.trans (Module.finrank_pi ℚ).le).trans size
  exact Nat.not_succ_le_self q ((grow _ le_rfl).trans bound)

theorem Invar.backwards (h : Invar S U) (inj : Function.Injective S)
    (m : S x ∈ U) : x ∈ U := by
  let L : Module.End ℚ U := S.restrict h
  have i : Function.Injective L := fun a b g => Subtype.ext (inj (congrArg Subtype.val g))
  obtain ⟨y,e⟩ := LinearMap.surjective_of_injective i ⟨_,m⟩
  have z : y.val = x := inj (congrArg Subtype.val e)
  exact z ▸ y.property

def windowSpan (S : Op Q) (x : Col Q) (n : ℕ) :=
  Submodule.span ℚ {y | ∃ i < n, (S^i) x = y}

omit [Fintype Q] in
theorem window_mono (S : Op Q) (x : Col Q) : Monotone (windowSpan S x) := by
  intro i j le
  apply Submodule.span_mono
  rintro _ ⟨k,l,rfl⟩
  exact ⟨k,l.trans_le le,rfl⟩

omit [Fintype Q] in
theorem window_mem (S : Op Q) (x : Col Q) (h : a < n) :
    (S^a) x ∈ windowSpan S x n :=
  Submodule.subset_span (s := {y | ∃ i < n, (S^i) x = y}) ⟨a,h,rfl⟩

omit [Fintype Q] in
theorem window_invar (h : windowSpan S x (n+1) = windowSpan S x n) :
    Invar S (windowSpan S x n) := by
  change windowSpan S x n ≤ (windowSpan S x n).comap S
  apply Submodule.span_le.mpr
  rintro _ ⟨a,l,rfl⟩
  apply Submodule.mem_comap.mpr
  rw [← h,← Module.End.mul_apply,← pow_succ']
  exact window_mem _ _ (Nat.succ_lt_succ l)

theorem window_zero (size : Fintype.card Q ≤ q) (inj : Function.Injective S)
    (h : ∀ i ≤ q, A ((S^(a+i)) x) = 0) (b : ℕ) : A ((S^b) x) = 0 := by
  let y := (S^a) x
  obtain ⟨n,l,g⟩ := plateau size (window_mono S y)
  have inv := window_invar g
  have sub : windowSpan S y n ≤ LinearMap.ker A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,u,rfl⟩
    apply LinearMap.mem_ker.mpr
    unfold y
    have t := h i (by omega)
    rwa [Nat.add_comm,pow_add,Module.End.mul_apply] at t
  have hy : (S^a) x ∈ windowSpan S y n := by
    rw [← g]
    exact window_mem (a := 0) S y (by omega)
  have hx : x ∈ windowSpan S y n :=
    (inv.power a).backwards (by rw [show ⇑(S^a) = (⇑S)^[a] from funext (Module.End.pow_apply _ _)]; exact inj.iterate _) hy
  exact LinearMap.mem_ker.mp (sub (inv.power b x hx))

omit [Fintype Q] in
theorem shift_injective (f : Equiv.Perm Q) : Function.Injective (shiftOp f) := by
  intro x y g
  funext i
  obtain ⟨j,rfl⟩ := f.surjective i
  exact congrFun g j

theorem short_test (size : Fintype.card Q ≤ q) (hit : A ((shiftOp f ^ b) x) ≠ 0)
    (a : ℕ) : ∃ i ≤ q, A ((shiftOp f ^ (a+i)) x) ≠ 0 := by
  by_contra! e
  exact hit (window_zero size (shift_injective f) e b)

end
end WSA
