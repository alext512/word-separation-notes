import WSA.Finite.RoundCounts
import WSA.Finite.Circle
import WSA.FiniteGap

/-! Every cyclic occurrence can be marked in the directed construction with no protected points. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace FiniteMask
open Finset

theorem cyclic_order (k : ℕ) :
    ∃ X : Fin (cycleCount k) → Finset ℕ, (∀ i, X i ∈ cyclicMasks k) ∧
      ∀ i j, i < j → (X j).card ≤ (X i).card ∧ ¬ X i ⊆ X j := by
  let le (A B : Finset ℕ) := decide (B.card ≤ A.card)
  let L := (cyclicMasks k).toList.mergeSort le
  have len : L.length = cycleCount k := by simp [L,cyclic_card]
  have sort : L.Pairwise (fun a b => le a b = true) :=
    List.sorted_mergeSort (by simp [le]; intros; omega) (by simp [le]; intros; omega) _
  have nd : L.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
  let z : Fin (cycleCount k) → Fin L.length := Fin.cast len.symm
  refine ⟨fun i => L.get (z i),fun i => ?_,fun i j h => ?_⟩
  · have g := L.get_mem (z i)
    rw [List.mem_mergeSort,Finset.mem_toList] at g
    exact g
  · have lt : z i < z j := h
    have card := of_decide_eq_true (List.pairwise_iff_get.mp sort _ _ lt)
    exact ⟨card,fun p => ne_of_lt lt ((List.nodup_iff_injective_get.mp nd)
      (Finset.eq_of_subset_of_card_le p card))⟩

theorem cyclic_eraser {q : ℕ} (size : 12 ≤ q) (many : q < cycleCount q) :
    Nonempty (Eraser (binaryTable q) 11 (Tail q) (cycleCount q) (tourCost q (cycleCount q))) := by
  obtain ⟨X,m,h⟩ := cyclic_order q
  choose R g e up down using fun i => linearize size (m i)
  apply build_eraser (closed_table (q := q) (by omega)) (by omega)
    (balance_table (by omega) (by omega)) many (fun i => ↑(X i))
  · exact fun i _ p => mem_range.mp ((mem_cyclicMasks.mp (m i)).1 p)
  · exact fun i j l p => (h i j l).2 (coe_subset.mp p)
  · exact fun i => ((g i).grow size le_rfl).trans (up i).move
  · intro i j ij
    have le : (R j).card ≤ (R i).card := by rw [e,e]; exact (h i j ij).1
    exact (down i).trans (((g i).shrink (g j) le size le_rfl).trans (up j))
  · exact fun i => ((g i).erase size le_rfl).via (down i)

def cyclicLength (q : ℕ) :=
  directCost (cycleCount q) (cycleCount q-2) (tourCost q (cycleCount q))

theorem cyclic_directed {q L : ℕ} (size : 12 ≤ q) (many : q < cycleCount q)
    (len : cyclicLength q ≤ L) :
    ∃ v u, PairAt L v u ∧ d v u ≤ q ∧ cycleCount q-1 ≤ p v u := by
  obtain ⟨E⟩ := cyclic_eraser size many
  have c := closed_table (q := q) (by omega)
  let A := E.first c (by omega) ∅ (by simp)
  have r := (table_rotor (by omega : 0 < q)).first c
  let n := cycleCount q - 2
  obtain ⟨Z⟩ := A.toggle (n := n) (by unfold n; omega)
  let V := directed n Z.X Z.X
  let U := directed n Z.X Z.Y
  have a : Single _ V _ _ := ((Z.yes.repeat n).cat Z.yes).cat (Z.yes.repeat (2*n^2))
  have b : Dead _ U _ := ((Z.yes.repeat n).kill Z.no).cat _
  have bound : V.length ≤ L := by
    unfold V
    rw [len_directed]
    exact (Nat.mul_le_mul_left _ Z.len).trans len
  have ne : V ≠ U := by intro e; rw [e] at a; exact a.ne_dead b
  have bal := Z.bal.directed n
  have pair := bal.padAt ne bound
  have hard := (Z.equal.directed.pad bal L).lt pair.diff
  obtain ⟨f,hf⟩ := r.power (L-V.length)
  have small := (d_le (nfa_bound _ ((a.cat (hf _)).separate_dead
    (b.cat (List.replicate (L-U.length) false))))).trans (Fintype.card_fin q).le
  exact ⟨_,_,pair,small,(show cycleCount q-1 ≤ n+1 by unfold n; omega).trans hard⟩


theorem at_fourteen (L : ℕ) (large : cyclicLength 14 ≤ L) :
    ∃ v u, PairAt L v u ∧ 11 ≤ d v u ∧ d v u ≤ 14 ∧ 1821 ≤ p v u := by
  obtain ⟨v,u,pair,upper,lower⟩ :=
    cyclic_directed (q := 14) (by decide) (by rw [cyclic_fourteen.1]; decide) large
  rw [cyclic_fourteen.1] at lower
  refine ⟨v,u,pair,?_,upper,lower⟩
  by_contra! h
  have a := (cost_chain pair.diff).2
  have : 1821 ≤ 2^10 := lower.trans (a.1.trans (a.2.trans
    (Nat.pow_le_pow_right (by decide) (by omega))))
  exact absurd this (by decide)

theorem at_fifteen (L : ℕ) (large : cyclicLength 15 ≤ L) :
    ∃ v u, PairAt L v u ∧ 13 ≤ d v u ∧ d v u ≤ 15 ∧ 4529 ≤ p v u := by
  obtain ⟨v,u,pair,upper,lower⟩ :=
    cyclic_directed (q := 15) (by decide) (by rw [cyclic_fifteen.1]; decide) large
  rw [cyclic_fifteen.1] at lower
  refine ⟨v,u,pair,?_,upper,lower⟩
  by_contra! h
  have a := (cost_chain pair.diff).2
  have : 4529 ≤ 2^12 := lower.trans (a.1.trans (a.2.trans
    (Nat.pow_le_pow_right (by decide) (by omega))))
  exact absurd this (by decide)

end FiniteMask

end
end WSA
