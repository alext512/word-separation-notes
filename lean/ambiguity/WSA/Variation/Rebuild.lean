import WSA.Variation.Orbit
import WSA.Variation.Heights

/-! Eliminating all but the marked orbit equations by a finite triangular sum. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Marking
variable {Q : Type} [Fintype Q] {T : Tab Q} {f : Equiv.Perm Q} {q D : ℕ}
  (M : Marking f)

abbrev Keys := Option ↥M.reps

def slot (i : Q) : M.Keys :=
  if h : leader f i ∈ M.reps then some ⟨leader f i,h⟩ else none

def initial : Col M.Keys →ₗ[ℚ] Col Q where
  toFun v i := v (M.slot i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rebuild (T : Tab Q) (q : ℕ) : Col M.Keys →ₗ[ℚ] Col Q :=
  ∑ n ∈ Finset.range q, (act (transient T M.marked) (runB n)).comp M.initial

theorem rebuild_apply (v : Col M.Keys) (T : Tab Q) (q : ℕ) :
    M.rebuild T q v = ∑ n ∈ Finset.range q, act (transient T M.marked) (runB n) (M.initial v) := by
  simp only [rebuild,LinearMap.sum_apply,LinearMap.comp_apply]

theorem rebuild_bound (e : EU T) (size : Fintype.card Q ≤ q)
    {v : Col M.Keys} (h : BoundedCol D v) :
    BoundedCol (q*(q*D)) (M.rebuild T q v) := by
  rw [rebuild_apply]
  intro i
  rw [Finset.sum_apply]
  have z (n : ℕ) := bounded_act (T := transient T M.marked) (runB n) size
    (fun x y => (transient_val_le T M.marked n x y).trans (e _ _ _))
    (v := M.initial v) (D := D) (fun j => h (M.slot j))
  simpa only [Finset.card_range] using Small.sum (Finset.range q)
    (fun n => act (transient T M.marked) (runB n) (M.initial v) i) (fun n _ => z n i)

theorem recursion (s : Spins T f) (e : EU T) (st : Strong T) (size : Fintype.card Q ≤ q)
    (v : Col M.Keys) :
    M.rebuild T q v = M.initial v + act (transient T M.marked) [true] (M.rebuild T q v) := by
  let R := transient T M.marked
  let z (n : ℕ) := act R (runB n) (M.initial v)
  have last : z q = 0 := by
    have t : val R (runB q) = 0 := transient_zero e st s M.fixed (M.contains M.root) size
    funext i
    simp [z,act_apply,t]
  have nxt (n) : act R [true] (z n) = z (n+1) := by
    unfold z
    rw [show runB (n+1) = [true]++runB n by simp [runB,List.replicate_succ],
      act_cat,Module.End.mul_apply]
  have t := Finset.sum_range_succ' z q
  rw [Finset.sum_range_succ,last,add_zero,add_comm (∑ i ∈ Finset.range q, z (i+1))] at t
  rw [rebuild_apply]
  change ∑ n ∈ Finset.range q, z n = M.initial v +
    act R [true] (∑ n ∈ Finset.range q, z n)
  rw [map_sum]
  simp_rw [nxt]
  exact t.trans (by simp [z,runB])

theorem at_marked (s : Spins T f) (e : EU T) (st : Strong T) (size : Fintype.card Q ≤ q)
    (v : Col M.Keys) {i : Q} (h : i ∈ M.marked) :
    M.rebuild T q v i = v (M.slot i) := by
  rw [M.recursion s e st size v,Pi.add_apply,act_apply]
  simp [transient,outside,h,initial]

theorem at_rep (s : Spins T f) (e : EU T) (st : Strong T) (size : Fintype.card Q ≤ q)
    (v : Col M.Keys) (a : M.reps) :
    M.rebuild T q v a.val = v (some a) := by
  rw [M.at_marked s e st size _ (M.contains a)]
  simp [slot,M.canon _ a.property,a.property]

theorem rebuild_fixed (s : Spins T f) (e : EU T) (st : Strong T) (size : Fintype.card Q ≤ q)
    (v : Col M.Keys) : Fixed f (M.rebuild T q v) := by
  intro i
  by_cases h : i ∈ M.marked
  · have g : f i ∈ M.marked := by change leader f (f i) ∈ M.reps; rw [leader_next]; exact h
    rw [M.at_marked s e st size _ g,M.at_marked s e st size _ h]
    simp [slot,leader_next]
  · rw [M.fixed i h]

theorem at_unmarked (s : Spins T f) (e : EU T) (st : Strong T) (size : Fintype.card Q ≤ q)
    (v : Col M.Keys) {i : Q} (h : i ∉ M.marked) :
    driftMean T q (M.rebuild T q v) i + v none = M.rebuild T q v i := by
  have r := congrFun (M.recursion s e st size v) i
  have a : M.initial v i = v none := by
    change v (M.slot i) = v none
    rw [slot,dif_neg (show leader f i ∉ M.reps from h)]
  have d : Function.minimalPeriod f i = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.mpr (M.fixed i h)
  rw [s.mean size,d]
  rw [Pi.add_apply,a] at r
  simpa [act_apply,transient,outside,h,add_comm] using r.symm

end Marking

end
end WSA
