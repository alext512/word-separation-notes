import WSA.Finite.Evaluate

/-! Reachable row closure with disjoint successor supports certifies all word products. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Sample.Test

open Finset
variable {D : Test} {w : Word} {b : Bool}

def Closed (D : Test) (L : List ℕ) := ∀ s ∈ L, ∀ b, image s (D.letter b) ∈ L
def Covers (D : Test) := ∀ i : Fin D.n, 2^i.val ∈ D.basis
def Unique (D : Test) := ∀ s ∈ D.basis, ∀ b, separate s (D.letter b) = true

theorem Closed.word {L : List ℕ} (a : D.Closed L) (w : Word) {s : ℕ} (e : s ∈ L) :
    D.liftRow s w ∈ L := by
  induction w generalizing s with
  | nil => exact e
  | cons b w ih => exact ih (a _ e b)

theorem eu (h : D.Sizes) (g : D.Closed D.basis) (m : D.Covers) (a : D.Unique) : EU D.table := by
  intro w i j
  induction w using List.reverseRecOn generalizing j with
  | nil =>
    have start {Q : Type} [Fintype Q] (T : Tab Q) (x y : Q) : val T [] x y ≤ 1 := by
      rw [val_nil,Matrix.one_apply]
      split <;> omega
    exact start _ _ _
  | append_singleton w b ih =>
    have t := a _ (g.word w (m i)) b
    by_cases v : 0 < val D.table (w++[b]) i j
    · have r := (support _ _ _ _).mp v
      rw [path_append,path_bit] at r
      obtain ⟨k,p,x⟩ := r
      rw [val_append,val_bit,Matrix.mul_apply,sum_eq_single_of_mem k (mem_univ _)]
      · rw [indic_apply,if_pos x,mul_one]
        exact ih k
      · intro l _ d
        by_cases f : D.table b l j
        · have u : ¬ Path D.table w i l := by
            intro q
            apply d
            apply Fin.ext
            exact unique_preimage t (by rw [h]; exact l.isLt) (by rw [h]; exact k.isLt)
              ((point h _ _ _).mpr q) ((point h _ _ _).mpr p) f x
          rw [Nat.eq_zero_of_not_pos (mt (support _ _ _ _).mp u),zero_mul]
        · rw [indic_apply,if_neg f,mul_zero]
    · omega

end Sample.Test

end
end WSA
