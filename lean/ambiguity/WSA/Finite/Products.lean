import WSA.Finite.Grid

/-! Reflect the required and allowed edges of the second relation into three-by-three Boolean products. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace FiniteRelation
open Finset

def sem (X : Grid) := rel (edges X)

theorem read_iff (X : Grid) (i j : Site) : entry X i j = true ↔ sem X i j :=
  (mem_edges X i j).symm

def times (X Y : Grid) : Grid :=
  matrix fun i j => someSite fun k => entry X i k && entry Y k j

theorem times_eq (X Y : Grid) : sem (times X Y) = sem X ⨾ sem Y := by
  funext i j
  apply propext
  rw [← read_iff,times,at_matrix,some_iff]
  simp only [comp,Bool.and_eq_true,read_iff]

def twice (X : Grid) := times X X
def thrice (X : Grid) := times (twice X) X
def suffix (X : Grid) := thrice (twice (thrice X))
def middleTest (X : Grid) := times (thrice X) (times X (suffix X))

theorem double_eq (X : Grid) : sem (twice X) = rp (sem X) 2 := by
  rw [twice,times_eq,rp_succ,rp_one]

theorem triple_eq (X : Grid) : sem (thrice X) = rp (sem X) 3 := by
  rw [thrice,times_eq,double_eq,rp_succ' _ 2]

theorem add_powers {X Y : Grid} {R : Rel Site} {i j : ℕ}
    (h : sem X = rp R i) (g : sem Y = rp R j) : sem (times X Y) = rp R (i+j) := by
  rw [times_eq,h,g,rp_add]

theorem ending_eq (X : Grid) : sem (suffix X) = rp (sem X) 18 := by
  have s := add_powers (triple_eq X) (triple_eq X)
  exact add_powers (add_powers s s) s

theorem middle_eq (X : Grid) : sem (middleTest X) = test 3 (edges X) (edges X) := by
  rw [middleTest,times_eq,triple_eq,times_eq,ending_eq]
  rfl

theorem return_iff {R : Rel Site} {i j : Site} :
    (∃ k, rp R k i j) ↔ i = j ∨ R i j ∨ rp R 2 i j := by
  constructor
  · intro h
    obtain ⟨k,s,e⟩ := short_path h
    rw [Fintype.card_fin] at s
    have d : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases d with rfl|rfl|rfl
    · exact Or.inl e
    · rw [rp_one] at e
      exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  · rintro (e|e|e)
    · exact ⟨0,e⟩
    · exact ⟨1,by rwa [rp_one]⟩
    · exact ⟨2,e⟩

def cyclic (X : Grid) : Grid := matrix fun i j =>
  entry X i j && (decide (j = i) || (entry X j i || entry (twice X) j i))

theorem cyclic_eq (X : Grid) : edges (cyclic X) = must (edges X) := by
  ext ⟨i,j⟩
  rw [mem_edges,cyclic,at_matrix,must,mem_filter]
  simp only [mem_univ,true_and,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    read_iff,double_eq,return_iff]
  rfl

def guards (a b c : Bool) := !(a && b) || c

theorem guards_iff (a b c : Bool) :
    guards a b c = true ↔ (a = true → b = true → c = true) := by
  cases a <;> cases b <;> cases c <;> decide

def permittedGrid (X : Grid) : Grid := matrix fun i j =>
  everySite fun a => everySite fun b =>
    guards (entry (thrice X) a i) (entry (suffix X) j b) (entry (middleTest X) a b)

theorem permitted_eq (X : Grid) : edges (permittedGrid X) = allow 3 (edges X) := by
  ext ⟨i,j⟩
  rw [mem_edges,permittedGrid,at_matrix,mem_allow]
  simp only [mem_univ,true_and,every_iff,guards_iff,read_iff,triple_eq,ending_eq,
    middle_eq]
  rfl

end FiniteRelation

end
end WSA
