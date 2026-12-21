import WSA.Factors.Cycle

/-! All permutation cycles contribute separately, including repetitions of a prime. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Factors

open Matrix Polynomial Function Cycles

variable {Q : Type} [Fintype Q] [DecidableEq Q] {f : Perm Q} {i : Q} {t : ℕ}

def localStep (f : Perm Q) (i : Q) : {x // leader f x = i} → {x // leader f x = i} :=
  fun x => ⟨f x,(leader_next f x).trans x.property⟩

omit [DecidableEq Q] in
theorem local_power (f : Perm Q) (i : Q) (x : {x // leader f x = i}) (n : ℕ) :
    ((localStep f i)^[n] x).val = f^[n] x.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    exact congrArg f ih

theorem block (h : i ∈ reps f) :
    ((step f).toSquareBlock (leader f) i).charpoly = X^(minimalPeriod f i) - 1 := by
  let J := {x // leader f x = i}
  have eq : (step f).toSquareBlock (leader f) i = step (localStep f i) := by
    ext x y
    change (step f) x.val y.val = _
    rw [entry,entry]
    exact if_congr ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩ rfl rfl
  have E := mem_reps.mp h
  let u : J := ⟨i,E⟩
  rw [eq]
  apply cycle (i := u)
  · rw [Fintype.card_subtype,← Cycles.card]
    congr 1
    ext x
    rw [mem_filter,Cycles.mem,← leader_iff,E]
    simp
  · apply Subtype.ext
    rw [local_power]
    exact isPeriodicPt_minimalPeriod f i
  · intro a ha b hb k
    have e := congrArg Subtype.val k
    rw [local_power,local_power] at e
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod ha hb).mp e

omit [DecidableEq Q] in
theorem images (f : Perm Q) (d : DecidableEq Q) :
    @Finset.image Q Q d (leader f) univ = reps f := by
  rw [Subsingleton.elim d (fun x y : Q => Classical.propDecidable (x = y))]
  rfl

theorem ordered {A : Type} [Fintype A] [LinearOrder A] (f : Perm A) :
    (step f).charpoly = ∏ i ∈ reps f, ((X : ℚ[X])^(minimalPeriod f i) - 1) := by
  have h : (step f).BlockTriangular (leader f) := by
    intro x y g
    rw [entry,if_neg]
    exact fun e => g.ne (by rw [← e,leader_next])
  refine (Matrix.BlockTriangular.charpoly _ h).trans ?_
  rw [images]
  apply prod_congr rfl
  intro i hi
  exact block hi

theorem all (f : Perm Q) :
    (step f).charpoly = ∏ i ∈ reps f, ((X : ℚ[X])^(minimalPeriod f i) - 1) := by
  letI o := LinearOrder.lift' (Fintype.equivFin Q) (Fintype.equivFin Q).injective
  have e := ordered f
  rw [Subsingleton.elim o.toDecidableEq (inferInstance : DecidableEq Q)] at e
  exact e

theorem shift_matrix (f : Perm Q) : LinearMap.toMatrix' (shiftOp f) = step f := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  rfl

theorem decomposition (h : PrimeCycles f t) :
    (LinearMap.toMatrix' (shiftOp f)).charpoly =
    (X-1)^(reps f).card * ∏ i ∈ moving f, cyclotomic (minimalPeriod f i) ℚ := by
  rw [shift_matrix,all,moving,prod_filter,← prod_const,← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro i _
  by_cases s : f i = i
  · rw [if_neg (not_not.mpr s),mul_one,minimalPeriod_eq_one_iff_isFixedPt.mpr s,pow_one]
  · letI : Fact (minimalPeriod f i).Prime := ⟨h.1 i s⟩
    rw [if_pos s,cyclotomic_prime,mul_geom_sum]

end Factors

end
end WSA
