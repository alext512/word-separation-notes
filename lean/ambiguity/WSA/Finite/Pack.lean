import WSA.Finite.Grid

/-! Compact common-witness tests for two letters by elementary binary arithmetic. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace FiniteTable
open FiniteRelation

variable {α : Type}

def tack (a : Bool) (x : ℕ) := 2*x + if a then 1 else 0

theorem low_bit (a : Bool) (x : ℕ) : (tack a x).testBit 0 = a := by
  rw [Nat.testBit_zero]
  cases a <;> simp [tack,Nat.add_mod,Nat.mul_mod]

theorem high_bits (a : Bool) (x i : ℕ) : (tack a x).testBit (i+1) = x.testBit i := by
  rw [Nat.testBit_add_one,show tack a x / 2 = x by cases a <;> simp [tack]; omega]

theorem intersect (a b : Bool) (x y : ℕ) :
    (tack a x &&& tack b y) = tack (a && b) (x &&& y) := by
  apply Nat.eq_of_testBit_eq
  rintro (_|i)
  · rw [Nat.testBit_and,low_bit,low_bit,low_bit]
  · rw [Nat.testBit_and,high_bits,high_bits,high_bits,Nat.testBit_and]

def pack (f : α → Bool) : List α → ℕ
  | [] => 0
  | x :: xs => tack (f x) (pack f xs)

theorem pack_iff (f g : α → Bool) (xs : List α) :
    (pack f xs &&& pack g xs) ≠ 0 ↔ ∃ z ∈ xs, f z = true ∧ g z = true := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    rw [pack,pack,intersect]
    have t (b : Bool) (n : ℕ) : tack b n ≠ 0 ↔ b = true ∨ n ≠ 0 := by
      cases b <;> simp [tack]
    rw [t,Bool.and_eq_true,ih]
    simp

def triples (L : List α) : List (Three α) :=
  L.flatMap fun a => L.flatMap fun b => L.map fun c => (a,b,c)

theorem triples_full {L : List α} (e : ∀ a, a ∈ L) (x : Three α) : x ∈ triples L := by
  rcases x with ⟨a,b,c⟩
  exact List.mem_flatMap.mpr ⟨a,e a,List.mem_flatMap.mpr ⟨b,e b,List.mem_map.mpr ⟨c,e c,rfl⟩⟩⟩

def rowList := triples [true,false]

def rankList := triples ([0,1,2] : List Site)

def labels := rankList.flatMap fun r => rowList.map fun u => (r,u)

theorem all_rows (u : Row) : u ∈ rowList :=
  triples_full (by intro a; cases a <;> simp) u

theorem all_labels (v : Three Site × Row) : v ∈ labels := by
  obtain ⟨r,u⟩ := v
  have m : r ∈ rankList := triples_full (by intro i; fin_cases i <;> decide) r
  exact List.mem_flatMap.mpr ⟨r,m,List.mem_map.mpr ⟨u,all_rows _,rfl⟩⟩

end FiniteTable

end
end WSA
