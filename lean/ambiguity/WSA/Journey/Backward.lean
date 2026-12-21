import WSA.Journey.Growth

/-! Growing from any working singleton to a 010101-marked target in the transpose. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Journey

open Transport

variable {n q k s : ℕ} {S R : Finset ℕ}

def stairs (n : ℕ) := pack {1,3,5,7} n
def extended (n : ℕ) := pack {1,3,5,7,9} n

theorem dual_shape (l : 10+n ≤ k) :
    (Within k (stairs n) ∧ DualMarked k (stairs n) ∧ (stairs n).card = 4+n) ∧
    (Within k (extended n) ∧ DualMarked k (extended n) ∧ (extended n).card = 5+n) := by
  have g (A : Finset ℕ) (t : ℕ) (w : Within 10 A) (e : A.card=t)
      (z : ∀ i < 6, i ∈ A ↔ i=1 ∨ i=3 ∨ i=5) :
      Within k (pack A n) ∧ DualMarked k (pack A n) ∧ (pack A n).card = t+n := by
    refine ⟨?_,⟨0,by omega,?_⟩,by rw [pack_card n w,e]⟩
    · intro i hi
      rcases (mem_pack _ _ _).mp hi with hi|hi
      · have := w i hi
        omega
      · exact lt_of_lt_of_le hi.2 l
    · intro i hi
      have r : i < 6 := by unfold Away at hi; omega
      rw [mem_pack,z i r,or_iff_left (by omega)]
  refine ⟨g _ _ ?_ ?_ ?_,g _ _ ?_ ?_ ?_⟩ <;>
    first | decide | (intro i hi; simp at *; omega)

theorem dual_seed (hk : 12 ≤ k) (h : k ≤ q) (hs : s < k) :
    Reach (revTab (binaryTable q)) k q 4 {s} ↑(stairs 0) := by
  refine (Reach.one_rev hk h (j := 1) hs (by omega)).cat
    (Reach.cat (a := 1) (b := 2) (R := {1,3}) ?_
      (Reach.cat (a := 1) (b := 1) (R := {1,3,5}) ?_ ?_))
  · apply Reach.dual_step (by omega) h (j := 0) (by omega)
    ext i
    simp [cell_in]
    omega
  · apply Reach.dual_step (by omega) h (j := 2) (by omega)
    ext i
    simp [cell_in]
    omega
  · apply Reach.dual_step (by omega) h (j := 4) (by omega)
    ext i
    simp [cell_in,stairs,mem_pack]
    omega

theorem dual_step (hk : 12 ≤ k) (h : k ≤ q) (n : ℕ) :
    Reach (revTab (binaryTable q)) k q 1 ↑(stairs n) ↑(extended n) := by
  apply Reach.dual_step (by omega) h (j := 6) (by omega)
  ext i
  simp [cell_in,stairs,extended,mem_pack]
  omega

theorem dual_build (hk : 12 ≤ k) (h : k ≤ q) (hs : s < k) (l : 10+n ≤ k) :
    Reach (revTab (binaryTable q)) k q (4+2*n) {s} ↑(stairs n) := by
  induction n with
  | zero => exact dual_seed hk h hs
  | succ n ih =>
    obtain ⟨a,b,c⟩ := (dual_shape (k := k) (n := n) (by omega)).2
    obtain ⟨d,e,f⟩ := (dual_shape l).1
    have r := Travel.dual (by omega) h a d b e (by omega)
    exact (((ih (by omega)).cat (dual_step hk h n)).cat r.reach).weaken (by omega)

theorem grow_rev (hk : 12 ≤ k) (h : k ≤ q) (hs : s < k)
    (w : Within k S) (m : DualMarked k S) (lo : 6 ≤ S.card) (hi : S.card+6 ≤ k) :
    Reach (revTab (binaryTable q)) k q (2*k) {s} ↑S := by
  have l : 10+(S.card-4) ≤ k := by omega
  obtain ⟨a,b,c⟩ := (dual_shape l).1
  have r := Travel.dual (by omega) h a w b m (by omega)
  exact ((dual_build hk h hs l).cat r.reach).weaken (by omega)

end Journey

end
end WSA
