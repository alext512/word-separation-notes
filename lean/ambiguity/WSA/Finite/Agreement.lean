import WSA.Finite.Verify
import WSA.Variation.Front
import Mathlib.Tactic.IntervalCases

/-! The exact transformation period and the two coded products in the finite test. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Sample

open Function

variable {Q : Type} [Fintype Q] {w : Word} {T : Tab Q}

theorem divides_period (d : ℕ) (u : 0 < d) (v : d ≤ 14) : d ∣ 360360 := by
  interval_cases d <;> decide

theorem steady (size : Fintype.card Q ≤ 14) (f : Q → Q) (x : Q) :
    f^[13+360360] x = f^[13] x := by
  let seq (i : Fin 15) := f^[i.val] x
  obtain ⟨i,j,v,e⟩ := Fintype.exists_ne_map_eq_of_card_lt seq (by rw [Fintype.card_fin]; omega)
  have a (k m : Fin 15) (h : k < m) (t : seq k = seq m) :
      IsPeriodicPt f 360360 (f^[13] x) := by
    have d : IsPeriodicPt f (m.val-k.val) (f^[k.val] x) := by
      change f^[m.val-k.val] (f^[k.val] x) = _
      rw [← iterate_add_apply,Nat.sub_add_cancel h.le]
      exact t.symm
    have g := (d.trans_dvd (divides_period _ (by omega) (by omega))).apply_iterate (13-k.val)
    rwa [← iterate_add_apply,Nat.sub_add_cancel (by omega : k.val ≤ 13)] at g
  rw [Nat.add_comm,iterate_add_apply]
  rcases lt_or_gt_of_ne v with p|p
  · exact a i j p e
  · exact a j i p e.symm

omit [Fintype Q] in
theorem repeated (R : Table Q) (b : Bool) (x : Q) (n : ℕ) :
    run R (List.replicate n b) x = (R b)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,run_cons,ih,iterate_succ_apply]

def shortLong := List.replicate 13 false ++ List.replicate (13+360360) true
def longShort := List.replicate (13+360360) false ++ List.replicate 13 true

theorem maps (size : Fintype.card Q ≤ 14) : EqualAction Q longShort shortLong := by
  intro R x
  rw [shortLong,longShort,run_append,run_append,repeated,repeated,repeated,repeated,
    steady size,steady size]

theorem coded (size : Fintype.card Q ≤ 14) (a : DetOn T w) (e : EU T) :
    val T (frontWord w longShort) = val T (frontWord w shortLong) := by
  have s : Path T (frontWord w longShort) = Path T (frontWord w shortLong) := by
    funext i j
    apply propext
    rw [a.compute,a.compute,maps size a.machine i]
  rw [e.indicator,e.indicator,s]

theorem coded_lengths (len : w.length = 742147) :
    (frontWord w longShort).length = 267460491275 ∧
    (frontWord w shortLong).length = 267460491275 ∧
    frontWord w longShort ≠ frontWord w shortLong := by
  have t : longShort ≠ shortLong := by
    intro e
    have c := congrArg (List.count false) e
    have cnt (i j : ℕ) : (List.replicate i false ++ List.replicate j true).count false = i :=
      by simp [List.count_replicate]
    rw [longShort,shortLong,cnt,cnt] at c
    omega
  refine ⟨?_,?_,fun x => t (front_injective _ x)⟩
  · rw [front_len,longShort,List.length_append,List.length_replicate,List.length_replicate,len]
  · rw [front_len,shortLong,List.length_append,List.length_replicate,List.length_replicate,len]

end Sample

end
end WSA
