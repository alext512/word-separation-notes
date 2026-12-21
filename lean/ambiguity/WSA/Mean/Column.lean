import WSA.Mean.Singular

/-! Find a nonzero adjugate column by a rank-one perturbation, and recover the sharp positive weight. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Mean

open Matrix Function Cycles ReversalCore Rotation
variable {Q : Type} [Fintype Q] [DecidableEq Q] {T : Tab Q} {P : Perm Q}
    {M : Matrix Q Q ℚ} {q t : ℕ} {x : Col Q} {i : Q}

def force (A : Matrix Q Q ℚ) (i : Q) :=
  A.updateCol i ((fun k => A k i) + (fun _ => 1))

theorem force_apply (A : Matrix Q Q ℚ) (i j : Q) (x : Col Q) :
    (force A i *ᵥ x) j = (A *ᵥ x) j + x i := by
  have t : x i = ∑ k : Q, if k=i then x k else 0 := by simp
  rw [t,Matrix.mulVec,Matrix.mulVec,dotProduct,dotProduct,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [force,Matrix.updateCol_apply]
  split
  · subst k; simp [Pi.add_apply,add_mul]
  · simp

theorem force_det (A : Matrix Q Q ℚ) (i : Q) :
    (force A i).det = A.det + ∑ j : Q, A.adjugate i j := by
  have eq : A.updateCol i (fun k => A k i) = A := by
    ext k l
    rw [Matrix.updateCol_apply]
    split <;> simp_all
  rw [force,Matrix.det_updateCol_add,eq,← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec]
  simp [Matrix.mulVec,dotProduct]

omit [DecidableEq Q] in
theorem system_of_step {c : ℚ} (s : Spins T P) (size : Fintype.card Q ≤ q)
    (a : ∀ j, (step T P *ᵥ x) j + c = x j) : Equation T P q x c := by
  refine ⟨fun i => (a (P i)).symm.trans ?_,?_⟩
  · rw [row_fixed T P x i,a]
  · rw [action s size] at a
    exact a

theorem invertible_force (s : Spins T P) (e : EU T) (st : Strong T) (i : Q) :
    (force (1-step T P) i).det ≠ 0 := by
  apply det_ne_of_kernel
  intro x h
  have a : Equation T P (Fintype.card Q) x (-x i) := by
    apply system_of_step s le_rfl
    intro j
    have g := congrFun h j
    rw [force_apply,sub_mulVec,one_mulVec,Pi.sub_apply,Pi.zero_apply] at g
    linarith
  rcases lt_trichotomy (x i) 0 with l|l|l
  · have g := a.positive_drift s e st (neg_pos.mpr l) i
    exact False.elim (not_lt_of_ge g.le l)
  · exact (a.zero s e st l).2
  · have g := a.neg.positive_drift s e st (neg_pos.mpr (neg_lt_zero.mpr l)) i
    exact False.elim (not_lt_of_ge (neg_nonpos.mpr l.le) g)

theorem adj_some (s : Spins T P) (e : EU T) (st : Strong T) (a : CompletePaths T) (i : Q) :
    ∃ j, 0 < (1-step T P).adjugate i j := by
  have u := invertible_force s e st i
  rw [force_det,singular s e a,zero_add] at u
  by_contra! h
  exact u (sum_eq_zero (fun j _ => le_antisymm (h j) ((mean_good s e).cert.nonneg i j)))

theorem adj_eigen (s : Spins T P) (e : EU T) (a : CompletePaths T) (j : Q) :
    step T P *ᵥ ((1-step T P).adjugateᵀ j) = (1-step T P).adjugateᵀ j := by
  have g : (1-step T P) * (1-step T P).adjugate = 0 := by
    rw [Matrix.mul_adjugate,singular s e a,zero_smul]
  rw [sub_mul,one_mul,sub_eq_zero] at g
  exact congrArg (fun A : Matrix Q Q ℚ => Aᵀ j) g.symm

structure Sharp (T : Tab Q) (P : Perm Q) (q t : ℕ) (r : Col Q) : Prop where
  fixed : Fixed P r
  eigen : step T P *ᵥ r = r
  pos : ∀ i, 0 < r i
  bound : BoundedCol (q*q^t) r

theorem sharp_column (s : Spins T P) (e : EU T) (st : Strong T) (a : CompletePaths T)
    (cy : PrimeCycles P t) (size : Fintype.card Q ≤ q) (qp : 0 < q) :
    ∃ j, Sharp T P q t ((denominator P : ℚ) • (1-step T P).adjugateᵀ j) := by
  obtain ⟨i,_⟩ := a []
  obtain ⟨j,h⟩ := adj_some s e st a i
  let r := (denominator P : ℚ) • (1-step T P).adjugateᵀ j
  have g : step T P *ᵥ r = r := by unfold r; rw [Matrix.mulVec_smul,adj_eigen s e a]
  have z : Equation T P q r 0 := system_of_step s size (by intro k; rw [g,add_zero])
  have p : 0 < r i := mul_pos (by exact_mod_cast denominator_pos P) h
  have pos := (z.sign s e st p).2
  refine ⟨j,z.fixed,g,pos,fun k => ⟨clear_adj T P k j,?_⟩⟩
  change |r k| ≤ _
  rw [abs_of_pos (pos k),Nat.cast_mul,mul_comm (q:ℚ)]
  have l : (denominator P : ℚ) ≤ (q^t:ℕ) := by exact_mod_cast denominator_le cy size qp
  have b := (mean_good s e).adjugate k j
  exact mul_le_mul l (b.2.trans (Nat.cast_le.mpr size)) b.1 (Nat.cast_nonneg _)

variable {r : Col Q}

omit [DecidableEq Q] in
theorem Sharp.standard (h : Sharp T P q t r) (s : Spins T P) (size : Fintype.card Q ≤ q)
    (qp : 0 < q) : Weight T P q t r := by
  refine ⟨h.fixed,?_,h.pos,h.bound.mono ?_⟩
  · rw [← action s size,h.eigen]
  · rw [mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right qp (by omega)

omit [DecidableEq Q] in
theorem Sharp.drift (h : Sharp T P q t r) (s : Spins T P) (size : Fintype.card Q ≤ q)
    (hq : 2 ≤ q) : driftMean T (q^2-1) r = r := by
  have g : q+1 ≤ q^2 := by nlinarith
  rw [← action s (show Fintype.card Q ≤ q^2-1 by omega),h.eigen]

omit [DecidableEq Q] in
theorem Sharp.cap (h : Sharp T P q t r) (e : EU T) (size : Fintype.card Q ≤ q)
    (u : Word) : BoundedCol (q^2*q^t) (act T u r) := by
  rw [sq,mul_assoc]
  exact e.bounded_act size _ h.bound

end Mean

end
end WSA
