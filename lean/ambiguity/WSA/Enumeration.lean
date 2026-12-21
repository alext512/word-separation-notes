import WSA.Traversal
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Sort

/-! Increasing cut positions, decreasing weights and the exact binary eraser. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {k q : ℕ} {S : Finset ℕ}

def masks (k : ℕ) := (Finset.range k).powerset.filter (Good k)

/-- The number mₖ of good binary masks on the k working sites. -/
def mCount (k : ℕ) := (masks k).card

theorem Within.subset (w : Within k S) : S ⊆ Finset.range k :=
  fun i a => Finset.mem_range.mpr (w i a)

theorem mem_masks : S ∈ masks k ↔ Good k S := by
  rw [masks,Finset.mem_filter,Finset.mem_powerset]
  exact ⟨And.right,fun p => ⟨p.inside.subset,p⟩⟩

theorem mCount_le (k : ℕ) : mCount k ≤ 2^k := by
  have t := Finset.card_le_card (Finset.filter_subset (Good k) (Finset.range k).powerset)
  rw [Finset.card_powerset,Finset.card_range] at t
  exact t

theorem cut_order (k : ℕ) :
    ∃ X : Fin (mCount k) → Finset ℕ, (∀ i, Good k (X i)) ∧
      ∀ i j, i < j → (X j).card ≤ (X i).card ∧ ¬ X i ⊆ X j := by
  let le (A B : Finset ℕ) := decide (B.card ≤ A.card)
  let L := (masks k).toList.mergeSort le
  have len : L.length = mCount k := by simp [L,mCount]
  have sort : L.Pairwise (fun a b => le a b = true) :=
    List.sorted_mergeSort (by simp [le]; intros; omega) (by simp [le]; intros; omega) _
  have nd : L.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
  let z : Fin (mCount k) → Fin L.length := Fin.cast len.symm
  refine ⟨fun i => L.get (z i),fun i => ?_,fun i j h => ?_⟩
  · have g := L.get_mem (z i)
    rw [List.mem_mergeSort,Finset.mem_toList,mem_masks] at g
    exact g
  · have lt : z i < z j := h
    have card := of_decide_eq_true (List.pairwise_iff_get.mp sort _ _ lt)
    exact ⟨card,fun p => ne_of_lt lt ((List.nodup_iff_injective_get.mp nd)
      (Finset.eq_of_subset_of_card_le p card))⟩

/-- The two tail labels can be kept for the two-direction experiment or
omitted for the directed experiment. All costs include the binary spelling. -/
theorem binary_eraser (hk : 12 ≤ k) (h : k ≤ q) (size : q ≤ k+2) (big : q < mCount k) :
    Nonempty (Eraser (binaryTable q) 11 (Tail k) (mCount k) (tourCost q (mCount k))) := by
  obtain ⟨X,g,lt⟩ := cut_order k
  exact build_eraser (closed_table (by omega)) size (balance_table (by omega) (by omega))
    big (fun i => ↑(X i)) (fun i _ m => (g i).inside _ m)
    (fun i j e p => (lt i j e).2 (Finset.coe_subset.mp p)) (fun i => (g i).grow hk h)
    (fun i j e => (g i).shrink (g j) (lt i j e).1 hk h) (fun i => (g i).erase hk h)

end
end WSA
