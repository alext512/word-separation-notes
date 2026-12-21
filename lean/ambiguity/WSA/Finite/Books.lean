import WSA.Finite.Scores

/-! A binary table passes exactly when the two one-letter signatures have a common bit. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace FiniteTable
open Finset FiniteRelation

variable {α β : Type}

def adding (L : List α) (f : α → ℕ) := (L.map f).sum

theorem adding_map (g : α → β) (L : List α) (f : β → ℕ) :
    adding (L.map g) f = adding L (fun x => f (g x)) := by
  simp only [adding,List.map_map,Function.comp_def]

theorem adding_flat (g : α → List β) (L : List α) (f : β → ℕ) :
    adding (L.flatMap g) f = adding L (fun x => adding (g x) f) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    unfold adding at *
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

theorem adding_three (L : List α) (f : Three α → ℕ) :
    adding (triples L) f = sumThree (adding L) f := by
  simp only [triples,sumThree,adding_flat,adding_map]

theorem adding_bits : adding [true,false] = sumBits := by
  funext f
  simp [adding,sumBits]

def book (f : Grid → ℕ) := (triples rowList).map f

theorem adding_book (f : Grid → ℕ) (g : ℕ → ℕ) :
    adding (book f) g = ∑ X, g (f X) := by
  rw [book,adding_map,adding_three]
  have e : adding rowList = sumThree sumBits := by
    funext h
    rw [rowList,adding_three,adding_bits]
  rw [e]
  exact enumerate_eq _

def overlap (x y : ℕ) : ℕ := if (x &&& y) ≠ 0 then 1 else 0

def coincidences (L M : List ℕ) := adding L fun x => adding M (overlap x)

def selected (P : Tab Site → Prop) : Finset (Grid × Grid) :=
  univ.filter (fun z => P (table z.1 z.2))

theorem selected_iff (P : Tab Site → Prop) (z : Grid × Grid) :
    z ∈ selected P ↔ P (table z.1 z.2) := by simp only [selected,mem_filter,mem_univ,true_and]

theorem matching (P : Tab Site → Prop) (f : Grid → ℕ)
    (test : ∀ X Y, (f X &&& f Y) ≠ 0 ↔ P (table X Y)) :
    coincidences (book f) (book f) = (selected P).card := by
  rw [selected,card_filter,Fintype.sum_prod_type,coincidences,adding_book]
  apply sum_congr rfl
  intro X _
  rw [adding_book]
  apply sum_congr rfl
  intro Y _
  simp only [overlap,test]

def positive (L : List ℕ) := L.filter (fun x => x != 0)

theorem adding_positive (f : ℕ → ℕ) (zero : f 0 = 0) (L : List ℕ) :
    adding (positive L) f = adding L f := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases h : a = 0
    · subst a
      simpa [positive,adding,zero] using ih
    · simp [positive,adding,h] at ih ⊢
      exact ih

theorem positive_coincidences (L M : List ℕ) :
    coincidences L M = coincidences (positive L) (positive M) := by
  unfold coincidences
  have z (L : List ℕ) : adding L (overlap 0) = 0 := by
    induction L with
    | nil => rfl
    | cons a L ih => simp only [adding,List.map_cons,List.sum_cons] at ih ⊢; simp [ih,overlap]
  rw [adding_positive _ (z _)]
  have t : (fun x => adding (positive M) (overlap x)) =
      (fun x => adding M (overlap x)) := by
    funext x
    exact adding_positive _ (by simp [overlap]) M
  rw [t]

def sublist (a : Row) := rowList.flatMap fun b => rowList.map fun c => (a,b,c)

def chunk (f : Grid → ℕ) (a : Row) := positive ((sublist a).map f)

theorem chunks (f : Grid → ℕ) : positive (book f) = rowList.flatMap (chunk f) := by
  have t (L : List Row) :
      positive ((L.flatMap sublist).map f) = L.flatMap (chunk f) := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      unfold positive at *
      rw [List.flatMap_cons,List.map_append,List.filter_append,ih,List.flatMap_cons]
      rfl
  exact t rowList

theorem inside_count :
    (selected Within).card = coincidences (book insideCode) (book insideCode) :=
  (matching Within _ local_iff).symm

theorem whole_count :
    (selected EU).card = coincidences (book wholeCode) (book wholeCode) :=
  (matching EU _ global_iff).symm

end FiniteTable

end
end WSA
