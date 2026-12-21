import WSA.Finite.Blanks

/-! Counting one- and two-state tables by adding empty rows and columns. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace FiniteTable
open Finset FiniteRelation

def restricted (n : ℕ) (f : Grid → ℕ) (X : Grid) := if blank n X then f X else 0

def subtotal (n : ℕ) (f : Grid → ℕ) :=
  coincidences (positive (book (restricted n f))) (positive (book (restricted n f)))

theorem subtotal_eq (n : ℕ) (P : Tab Site → Prop) (f : Grid → ℕ)
    (test : ∀ X Y, (f X &&& f Y) ≠ 0 ↔ P (table X Y)) :
    (padded n P).card = subtotal n f := by
  rw [subtotal,← positive_coincidences,coincidences,adding_book,padded,card_filter,
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro X _
  rw [adding_book]
  apply sum_congr rfl
  intro Y _
  by_cases a : blank n X = true <;> by_cases b : blank n Y = true <;>
    simp [overlap,restricted,a,b,test]

theorem total_local {n : ℕ} (h : n ≤ 3) :
    (tested n Within).card = subtotal n insideCode := by
  rw [padded_count h Within Within (fun _ _ a => a.within)]
  exact subtotal_eq _ _ _ local_iff

theorem total_global {n : ℕ} (h : n ≤ 3) :
    (tested n EU).card = subtotal n wholeCode := by
  rw [padded_count h EU EU (fun _ _ a => a.eu)]
  exact subtotal_eq _ _ _ global_iff

theorem total_three (P : Tab Site → Prop) : padded 3 P = selected P := by
  have a (X : Grid) : blank 3 X = true :=
    (blank_iff 3 X).mpr fun i j _ => ⟨i.isLt,j.isLt⟩
  simp only [padded,selected,a,true_and]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count_two :
    (tested 2 Within).card = 147 ∧ (tested 2 EU).card = 113 := by
  rw [total_local (by decide : 2 ≤ 3),total_global (by decide : 2 ≤ 3)]
  constructor <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count_one :
    (tested 1 Within).card = 4 ∧ (tested 1 EU).card = 4 := by
  rw [total_local (by decide : 1 ≤ 3),total_global (by decide : 1 ≤ 3)]
  constructor <;> decide +kernel

def multiple {Q : Type} [Fintype Q] (T : Tab Q) := Within T ∧ ∃ w i j, 1 < val T w i j

theorem total_multiple (n : ℕ) :
    (tested n multiple).card = (tested n Within).card - (tested n EU).card := by
  have v : tested n EU ⊆ tested n Within := by
    intro z h
    have e := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _,fun w i j _ => e w i j⟩
  have t : tested n multiple = tested n Within \ tested n EU := by
    ext z
    simp [tested,multiple,EU]
  rw [t,card_sdiff v]

def total (P : ∀ n : ℕ, Tab (Fin n) → Prop) :=
  (tested 1 (P 1)).card + (tested 2 (P 2)).card + (tested 3 (P 3)).card

end FiniteTable

end
end WSA
