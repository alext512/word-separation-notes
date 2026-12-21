import WSA.Cyclic
import Mathlib.Data.Nat.ModEq

/-! Consecutive zero sums and a disjoint selection of removable lengths. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Removal
open Finset
variable {p n : ℕ} {S : Finset ℕ}

def first (xs : List ℕ) (n : ℕ) := (xs.take n).toFinset

theorem first_size {xs : List ℕ} (h : xs.Nodup) (len : n ≤ xs.length) :
    (first xs n).card = n := by
  rw [first,List.toFinset_card_of_nodup (h.sublist (List.take_sublist n xs)),
    List.length_take,min_eq_left len]

theorem consecutive {xs : List ℕ} (f : ℕ → ℕ) (h : xs.Nodup) (pos : 0 < p)
    (room : p ≤ xs.length) :
    ∃ i j, i < j ∧ j ≤ p ∧ (first xs j \ first xs i).Nonempty ∧
      p ∣ ∑ k ∈ first xs j \ first xs i, f k := by
  obtain ⟨i,j,a,b,e⟩ := collision (List.range p) (n := p) (by simp)
    (fun n => (∑ k ∈ first xs n, f k) % p)
    (fun _ _ => List.mem_range.mpr (Nat.mod_lt _ pos))
  have sub : first xs i ⊆ first xs j := by
    intro k m
    exact List.mem_toFinset.mpr (List.take_subset_take_left xs a.le (List.mem_toFinset.mp m))
  have z := Finset.sum_sdiff sub (f := f)
  refine ⟨i,j,a,b,Finset.card_pos.mp ?_,?_⟩
  · rw [Finset.card_sdiff sub,first_size h (b.trans room),
      first_size h (a.le.trans (b.trans room))]
    omega
  · have l : ∑ k ∈ first xs i, f k ≤ ∑ k ∈ first xs j, f k := by omega
    have d := (Nat.modEq_iff_dvd' l).mp (show Nat.ModEq p _ _ from e)
    rwa [show (∑ k ∈ first xs j, f k) - ∑ k ∈ first xs i, f k =
      ∑ k ∈ first xs j \ first xs i, f k by omega] at d

theorem harvest (f : ℕ → ℕ) (S : Finset ℕ) (pos : 0 < p) :
    ∃ T ⊆ S, S.card < T.card + p ∧ p ∣ ∑ i ∈ T, f i := by
  let A := S.powerset.filter fun T => p ∣ ∑ i ∈ T, f i
  have empty : ∅ ∈ A := by simp [A]
  obtain ⟨T,m,l⟩ := Finset.exists_max_image A Finset.card ⟨_,empty⟩
  obtain ⟨t,d⟩ := mem_filter.mp m
  have sub := mem_powerset.mp t
  refine ⟨T,sub,?_,d⟩
  by_contra! h
  have room : p ≤ (S \ T).toList.length := by
    rw [Finset.length_toList,card_sdiff sub]
    omega
  obtain ⟨i,j,_,_,n,z⟩ := consecutive f (Finset.nodup_toList _) pos room
  let V := first (S \ T).toList j \ first (S \ T).toList i
  have subset : V ⊆ S \ T := by
    intro k a
    have g := List.mem_toFinset.mp (mem_sdiff.mp a).1
    exact Finset.mem_toList.mp (List.take_subset j _ g)
  have dis : Disjoint T V := Finset.disjoint_left.mpr
    (fun _ a b => (mem_sdiff.mp (subset b)).2 a)
  have ht : T ∪ V ∈ A := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset sub (subset.trans sdiff_subset)),?_⟩
    rw [sum_union dis]
    exact dvd_add d z
  have g := l _ ht
  rw [card_union_of_disjoint dis] at g
  have nz : 0 < V.card := Finset.card_pos.mpr n
  omega

end Removal

end
end WSA
