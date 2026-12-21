import WSA.Mean.Groups
import WSA.Variation.Restriction

/-! A single simultaneous restriction with the literal trial count and length of V1 §§4–7. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Mean

open ReversalCore
variable {Q : Type} [Fintype Q] {T : Tab Q} {q t : ℕ} {u : Word}

theorem missed_incomplete (T : Tab Q) (w : Word) :
    missed (Lasts T) w ≤ live T w := by
  unfold missed live
  by_cases a : ∃ i j, Path T w i j
  · rw [if_pos a]
    split <;> norm_num
  have g : Lasts T w := by
    rintro i ⟨j,h⟩
    exact (a ⟨i,j,h⟩).elim
  rw [if_pos g,if_neg a]

theorem eligible (hq : 2 ≤ q) (size : Fintype.card Q ≤ q)
    (rot : RotorClass T t) (e : EU T) (st : Strong T) :
    Labelled.eligible (attempt q t) T := by
  obtain ⟨P,s,cy⟩ := rot
  by_cases a : CompletePaths T
  · obtain ⟨j,w⟩ := sharp_column s e st a cy size (by omega)
    refine le_trans (Draw.avg_mono _ ?_) (w.half s e cy size hq)
    intro v _
    unfold Rotation.failure missed
    split
    · split <;> norm_num
    · rename_i n
      split
      · rename_i g
        exact (n (g.lasts s (w.standard s size (by omega)) size)).elim
      · exact le_rfl
  · exact (Draw.avg_mono _ (fun v _ => missed_incomplete T v)).trans (half_zero s e a cy size hq)

theorem law_size (hq : 2 ≤ q) (w : Word) (h : (law q).Gets w) :
    1 ≤ w.length ∧ w.length ≤ q^4+1 := by
  rw [law,Moment.sample_eq hq] at h
  obtain ⟨i,rfl⟩ := h
  exact ⟨by simp [Draw.map,turn],Moment.step_length ((Moment.draw q).gets i)⟩

theorem attempt_size (hq : 2 ≤ q) (u : Word) (h : (attempt q t).Gets u) :
    groups q t * q ≤ u.length ∧ u.length ≤ groups q t * (q*(q^4+1)) := by
  simpa only [mul_one] using trials_size (n := groups q t)
    (D := group q) (fun v g => trials_size (n := q) (law_size hq) (u := v) g) h

theorem upper (hq : 2 ≤ q) (t : ℕ) :
    Labelled.times q * (groups q t * (q*(q^4+1))) ≤ 16*q^12*(q^t)^2*(q+1)^t := by
  have a : Labelled.times q ≤ 4*q^2 := by unfold Labelled.times; nlinarith
  have b : q^4+1 ≤ 2*q^4 := by
    have := Nat.pow_le_pow_left hq 4
    omega
  calc
    _ ≤ 4*q^2 * (groups q t * (q*(2*q^4))) :=
      Nat.mul_le_mul a (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b))
    _ = _ := by unfold groups limitSq; ring

theorem simultaneous (hq : 2 ≤ q) (t : ℕ) :
    ∃ W : Word, 0 < W.length ∧ W.length ≤ 16*q^12*(q^t)^2*(q+1)^t ∧ Restriction q t W := by
  obtain ⟨W,d,good⟩ := Labelled.all_tables q (attempt q t)
  obtain ⟨lo,hi⟩ := trials_size (attempt_size hq) d
  have lp : 0 < Labelled.times q := by unfold Labelled.times; omega
  refine ⟨W,(Nat.mul_pos lp (Nat.mul_pos (groups_pos hq t) (by omega))).trans_le lo,
    hi.trans (upper hq t),?_⟩
  intro Q _ size T st e s
  have a := (good Q size T (eligible hq size s e st)).detOn st e
  exact ⟨a.incomplete,fun _ => a⟩

end Mean

end
end WSA
