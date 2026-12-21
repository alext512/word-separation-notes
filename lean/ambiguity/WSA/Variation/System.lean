import WSA.Variation.Rebuild
import WSA.Variation.Cramer

/-! A square integral system indexed by marked orbits and the common drift. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Marking
variable {Q : Type} [Fintype Q] {T : Tab Q} {f : Equiv.Perm Q} {q t : ℕ}
  (M : Marking f)

def system (T : Tab Q) (q : ℕ) : Op M.Keys where
  toFun v
    | none => v (some M.root)
    | some a => ∑ n ∈ Finset.range (Function.minimalPeriod f a.val),
        (v (some a) - v none - act T [true] (M.rebuild T q v) (f^[n] a.val))
  map_add' v w := by
    funext a
    cases a with
    | none => rfl
    | some a =>
      simp only [Pi.add_apply, map_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
  map_smul' c v := by
    funext a
    cases a with
    | none => rfl
    | some a =>
      simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring

def entryBound (q : ℕ) := q * (1+1 + q*(q*(q*1)))

theorem system_bound (e : EU T) (size : Fintype.card Q ≤ q) (pos : 1 ≤ q)
    (v : Col M.Keys) (h : BoundedCol 1 v) :
    BoundedCol (entryBound q) (M.system T q v) := by
  rintro (_|a)
  · exact (h (some M.root)).mono (by unfold entryBound; exact Nat.mul_pos pos (by omega))
  · have g := e.bounded_act size [true] (M.rebuild_bound e size h)
    have l : Function.minimalPeriod f a.val ≤ q := Function.minimalPeriod_le_card.trans size
    exact (Small.sum (Finset.range (Function.minimalPeriod f a.val))
      (fun n => v (some a) - v none - act T [true] (M.rebuild T q v) (f^[n] a.val))
      (fun n _ => ((h (some a)).sub (h none)).sub (g _))).mono
      (Nat.mul_le_mul_right _ (by rw [Finset.card_range]; exact l))

theorem from_system (s : Spins T f) (e : EU T) (st : Strong T) (size : Fintype.card Q ≤ q)
    (v : Col M.Keys) (h : ∀ a : M.reps, M.system T q v (some a) = 0) :
    Equation T f q (M.rebuild T q v) (v none) := by
  have fix := M.rebuild_fixed s e st size v
  refine ⟨fix,fun i => ?_⟩
  by_cases m : i ∈ M.marked
  · let a : M.reps := ⟨leader f i,m⟩
    obtain ⟨n,hn⟩ := leader_mem f i
    rw [← (drift_fixed s size (M.rebuild T q v)).iter n i,← fix.iter n i,hn,
      show leader f i = a.val from rfl, M.at_rep s e st size, s.mean size]
    have p : (Function.minimalPeriod f a.val : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (period_pos _ _).ne'
    have r := h a
    change (∑ k ∈ Finset.range (Function.minimalPeriod f a.val),
        (v (some a) - v none - act T [true] (M.rebuild T q v) (f^[k] a.val))) = 0 at r
    rw [Finset.sum_sub_distrib, Finset.sum_const,Finset.card_range,nsmul_eq_mul] at r
    rw [← eq_sub_iff_add_eq]
    rw [div_eq_iff p]
    linarith
  · exact M.at_unmarked s e st size v m

theorem system_kernel (s : Spins T f) (e : EU T) (st : Strong T) (size : Fintype.card Q ≤ q)
    (v : Col M.Keys) (h : M.system T q v = 0) : v = 0 := by
  have sys := M.from_system s e st size v (fun a => congrFun h (some a))
  have norm : M.rebuild T q v M.root.val = 0 := by
    rw [M.at_rep s e st size]
    exact congrFun h none
  obtain ⟨c,z⟩ := sys.zero s e st norm
  funext a
  cases a with
  | none => exact c
  | some a =>
    rw [← M.at_rep s e st size v a,z]
    rfl

end Marking

end
end WSA
