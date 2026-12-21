import WSA.Journey.Witness
import WSA.Instructions

/-! Polynomial-length instructions for targeting, splitting and merging. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Journey

open Transport

variable {q k : ℕ} {f : Perm ℕ}

theorem doAt (hq : 1 ≤ q) (m : Short q (doubleCost q) f) :
    ∃ w, List.length w ≤ cost q ∧ ∀ i ≥ 6, Single (binaryTable q) w i (f i) := by
  obtain ⟨w,l,_,r⟩ := m.fwd.word
  have t : doubleCost q ≤ outsideCost q := Nat.le_mul_of_pos_left _ hq
  exact ⟨w,l.trans (t.trans (Nat.le_add_right _ _)),fun i h => (r i h).out⟩

theorem cycle_instruction (hk : 12 ≤ k) :
    ∃ w, List.length w ≤ 3*cost (k+2) ∧ Single (binaryTable (k+2)) w 11 (k+1) ∧
      Single (binaryTable (k+2)) w k 11 ∧ Single (binaryTable (k+2)) w (k+1) k := by
  have m : Short (k+2) (doubleCost (k+2)) (cycle3 11 (k+1) k) := by
    apply Transport.two_swaps <;> first | omega | unfold DataSite; omega
  obtain ⟨w,l,h⟩ := doAt (by omega) m
  refine ⟨w,by omega,?_,?_,?_⟩
  · have g := h 11 (by omega)
    rw [cycle3_apply _ _ _ _ (by omega) (by omega) (by omega),if_pos rfl] at g
    exact g
  · have g := h k (by omega)
    rw [cycle3_apply _ _ _ _ (by omega) (by omega) (by omega),
      if_neg (by omega),if_neg (by omega),if_pos rfl] at g
    exact g
  · have g := h (k+1) (by omega)
    rw [cycle3_apply _ _ _ _ (by omega) (by omega) (by omega),
      if_neg (by omega),if_pos rfl] at g
    exact g

theorem copy_instruction (hk : 12 ≤ k) :
    ∃ w, List.length w ≤ 3*cost (k+2) ∧ endsAt (binaryTable (k+2)) w k = {k,11} ∧ Single (binaryTable (k+2)) w (k+1) (k+1) := by
  have m : Short (k+2) (doubleCost (k+2)) (swap k 8 * swap 6 11) := by
    apply Transport.two_swaps <;> first | omega | unfold DataSite; omega
  obtain ⟨u,lu,h⟩ := doAt (by omega) m
  obtain ⟨v,lv,p⟩ := Transport.local_word (q := k+2) (j := 6) (by omega) (by omega)
  have a := h k (by omega)
  have b := h (k+1) (by omega)
  have c := h 8 (by omega)
  have d := h 6 (by omega)
  rw [Perm.mul_apply,swap_apply_of_ne_of_ne (by omega : k ≠ 6) (by omega : k ≠ 11),swap_apply_left] at a
  rw [Perm.mul_apply,swap_apply_of_ne_of_ne (by omega : k+1 ≠ 6) (by omega : k+1 ≠ 11),
    swap_apply_of_ne_of_ne (by omega) (by omega)] at b
  rw [Perm.mul_apply,swap_apply_of_ne_of_ne (by omega : (8:ℕ) ≠ 6) (by omega : (8:ℕ) ≠ 11),swap_apply_right] at c
  rw [Perm.mul_apply,swap_apply_left,swap_apply_of_ne_of_ne (by omega) (by omega)] at d
  have e : endsAt (binaryTable (k+2)) (u++v) k = {8,6} := by
    rw [a.thenEnds,endsAt,p]
    ext i
    simp [cell,or_comm,eq_comm]
  have := cell_cost (by omega : 6 ≤ k+2)
  exact ⟨_,by simp only [List.length_append]; omega,fork_send e c d,(b.cat (cell_rigid p (by omega)).out).cat b⟩

theorem merge_instruction (hk : 12 ≤ k) :
    ∃ w, List.length w ≤ 3*cost (k+2) ∧ Single (binaryTable (k+2)) w k (k+1) ∧
      Single (binaryTable (k+2)) w (k+1) k ∧ Single (binaryTable (k+2)) w 11 k := by
  have m : Short (k+2) (doubleCost (k+2)) (swap 11 7 * swap (k+1) 9) := by
    apply Transport.two_swaps <;> first | omega | unfold DataSite; omega
  have n : Short (k+2) (doubleCost (k+2)) (cycle3 7 k (k+1)) := by
    apply Transport.two_swaps <;> first | omega | unfold DataSite; omega
  obtain ⟨u,lu,h⟩ := doAt (by omega) m
  obtain ⟨w,lw,g⟩ := doAt (by omega) n
  obtain ⟨v,lv,p⟩ := Transport.local_word (q := k+2) (j := 6) (by omega) (by omega)
  have a := h k (by omega)
  have b := h (k+1) (by omega)
  have c := h 11 (by omega)
  rw [Perm.mul_apply,swap_apply_of_ne_of_ne (by omega : k ≠ k+1) (by omega : k ≠ 9),
    swap_apply_of_ne_of_ne (by omega) (by omega)] at a
  rw [Perm.mul_apply,swap_apply_left,swap_apply_of_ne_of_ne (by omega) (by omega)] at b
  rw [Perm.mul_apply,swap_apply_of_ne_of_ne (by omega : 11 ≠ k+1) (by omega : (11:ℕ) ≠ 9),swap_apply_left] at c
  have d := g 7 (by omega)
  have e := g k (by omega)
  rw [cycle3_apply _ _ _ _ (by omega) (by omega) (by omega),if_pos rfl] at d
  rw [cycle3_apply _ _ _ _ (by omega) (by omega) (by omega),if_neg (by omega),if_pos rfl] at e
  have j : Single (binaryTable (k+2)) v 7 7 := by
    rw [single_iff,p]
    intro i
    simp [cell,eq_comm]
  have z : Single (binaryTable (k+2)) v 9 7 := by
    rw [single_iff,p]
    intro i
    simp [cell]
  have := cell_cost (by omega : 6 ≤ k+2)
  exact ⟨_,by simp only [List.length_append]; omega,(a.cat (cell_rigid p (by omega)).out).cat e,(b.cat z).cat d,(c.cat j).cat d⟩

theorem wiring (hk : 12 ≤ k) :
    Nonempty (Wiring (binaryTable (k+2)) 11 k (k+1) (3*cost (k+2))) := by
  obtain ⟨R,l,x,y,z⟩ := cycle_instruction hk
  obtain ⟨I,o,m,n⟩ := copy_instruction hk
  obtain ⟨J,j,a,b,d⟩ := merge_instruction hk
  exact ⟨⟨by omega,R,I,J,l,o,j,x,y,z,m,n,a,b,d⟩⟩

end Journey

end
end WSA
