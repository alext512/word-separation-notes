import WSA.Mean.Matrix

/-! The contracted graph and its induced weighted action. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Mean

open Matrix Function ReversalCore Cycles
variable {Q : Type} [Fintype Q] {T : Tab Q} {P : Perm Q} {i j : Q} {u : Word}

def contracted (T : Tab Q) (P : Perm Q) (i j : Q) : ℚ :=
  (∑ a ∈ points P i, ∑ b ∈ points P j, (val T [true] a b : ℚ)) /
    (minimalPeriod P i : ℚ)

theorem orbit_entry (T : Tab Q) (P : Perm Q) (i j : Q) :
    step T P i j = (∑ a ∈ points P i, (val T [true] a j : ℚ)) / (minimalPeriod P i : ℚ) := by
  rw [step,Matrix.mul_apply,points,div_eq_inv_mul,mul_sum,Finset.sum_filter]
  simp only [J,wordMatrix,Matrix.of_apply,ite_mul,zero_mul]

theorem orbit_sum (T : Tab Q) (P : Perm Q) (i j : Q) :
    ∑ b ∈ points P j, step T P i b = contracted T P i j := by
  simp only [orbit_entry,← Finset.sum_div,contracted]
  rw [sum_comm]

theorem induced (T : Tab Q) (P : Perm Q) {x : Col Q} (h : Fixed P x) (i : Q) :
    (step T P *ᵥ x) i = ∑ j ∈ reps P, contracted T P i j * x j := by
  rw [Matrix.mulVec,dotProduct,
    ← sum_fiberwise_of_maps_to (s := univ) (g := leader P) (t := reps P) (fun _ _ => in_reps _ _)]
  refine sum_congr rfl fun j m => ?_
  have e : univ.filter (fun b => leader P b = j) = points P j := by
    ext b
    simp only [mem_filter,mem_univ,true_and,Cycles.mem,← leader_iff,
      mem_reps.mp m]
  rw [e,← orbit_sum,sum_mul]
  refine sum_congr rfl fun b g => ?_
  obtain ⟨n,rfl⟩ := Cycles.mem.mp g
  rw [h.iter n j]

theorem positive_entry (a : T true i j) (P : Perm Q) :
    0 < contracted T P (leader P i) (leader P j) := by
  apply div_pos _ (by exact_mod_cast period_pos _ _)
  have m : i ∈ points P (leader P i) :=
    Cycles.mem.mpr ((orbit_comm _ _ _).mpr (leader_mem P i))
  have n : j ∈ points P (leader P j) :=
    Cycles.mem.mpr ((orbit_comm _ _ _).mpr (leader_mem P j))
  have t : 0 < (val T [true] i j:ℚ) := by simp [a]
  have nn (a b : Q) : 0 ≤ (val T [true] a b : ℚ) := Nat.cast_nonneg _
  exact t.trans_le ((single_le_sum (fun b _ => nn i b) n).trans (single_le_sum
    (fun a _ => sum_nonneg (fun b _ => nn a b)) m))

def quotientEdge (T : Tab Q) (P : Perm Q) (a b : Q) :=
  a ∈ reps P ∧ b ∈ reps P ∧ 0 < contracted T P a b

theorem contract_path (s : Spins T P) (h : Path T u i j) :
    Relation.ReflTransGen (quotientEdge T P) (leader P i) (leader P j) := by
  induction u generalizing i with
  | nil => rw [show i=j from h]
  | cons b u ih =>
    obtain ⟨k,g,a⟩ := h
    cases b
    · have e := (s i k).mp g
      subst k
      simpa only [leader_next] using ih a
    · exact .head ⟨in_reps _ _,in_reps _ _,positive_entry g P⟩ (ih a)

theorem contracted_strong (s : Spins T P) (st : Strong T) (a : i ∈ reps P) (b : j ∈ reps P) :
    Relation.ReflTransGen (quotientEdge T P) i j := by
  obtain ⟨w,h⟩ := st i j
  simpa only [mem_reps.mp a,mem_reps.mp b] using contract_path s h

end Mean

end
end WSA
