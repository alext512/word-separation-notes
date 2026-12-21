import WSA.Finite.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! Nine Boolean coordinates parametrizing all relations on three labelled points. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace FiniteRelation
open Finset

abbrev Site := Fin 3
abbrev Three (α : Type) := α × α × α
abbrev Row := Three Bool
abbrev Grid := Three Row

def get {α : Type} (x : Three α) (i : Site) :=
  match i.val with
  | 0 => x.1
  | 1 => x.2.1
  | _ => x.2.2

def make {α : Type} (f : Site → α) : Three α := (f 0,f 1,f 2)

theorem at_make {α : Type} (f : Site → α) (i : Site) : get (make f) i = f i := by
  fin_cases i <;> rfl

theorem three_ext {α : Type} {x y : Three α} (e : ∀ i, get x i = get y i) : x = y :=
  Prod.ext (e 0) (Prod.ext (e 1) (e 2))

def entry (X : Grid) (i j : Site) := get (get X i) j

def matrix (f : Site → Site → Bool) : Grid := make fun i => make (f i)

theorem at_matrix (f : Site → Site → Bool) (i j : Site) : entry (matrix f) i j = f i j := by
  rw [entry,matrix,at_make,at_make]

def edges (X : Grid) : Edges Site := univ.filter (fun v => entry X v.1 v.2)

theorem mem_edges (X : Grid) (i j : Site) : (i,j) ∈ edges X ↔ entry X i j = true := by
  simp [edges]

theorem grid_ext {X Y : Grid} (e : ∀ i j, entry X i j = entry Y i j) : X = Y :=
  three_ext fun i => three_ext fun j => e i j

def gridEquiv : Grid ≃ Edges Site where
  toFun := edges
  invFun A := matrix fun i j => decide ((i,j) ∈ A)
  left_inv X := by
    apply grid_ext
    intro i j
    rw [at_matrix]
    simp [mem_edges]
  right_inv A := by
    ext ⟨i,j⟩
    rw [mem_edges,at_matrix,decide_eq_true_eq]

def sumBits (f : Bool → ℕ) := f true + f false

def sumThree {α : Type} (s : (α → ℕ) → ℕ) (f : Three α → ℕ) :=
  s fun a => s fun b => s fun c => f (a,b,c)

theorem sumThree_spec {α : Type} [Fintype α] {s : (α → ℕ) → ℕ}
    (h : ∀ f, s f = ∑ i, f i) (f : Three α → ℕ) : sumThree s f = ∑ x, f x := by
  simp only [sumThree,h,Fintype.sum_prod_type]

def enumerate (f : Grid → ℕ) := sumThree (sumThree sumBits) f

theorem enumerate_eq (f : Grid → ℕ) : enumerate f = ∑ X, f X :=
  sumThree_spec (sumThree_spec (fun g => (Fintype.sum_bool g).symm)) f

theorem enumerate_edges (f : Grid → ℕ) (g : Edges Site → ℕ)
    (e : ∀ X, f X = g (edges X)) : enumerate f = ∑ S, g S := by
  rw [enumerate_eq]
  exact Fintype.sum_equiv gridEquiv f g e

def tally (f : Site → ℕ) := f 0 + f 1 + f 2

def weight (X : Grid) := tally fun i => tally fun j => if entry X i j then 1 else 0

theorem weight_eq (X : Grid) : weight X = (edges X).card := by
  simp only [edges,card_filter,Fintype.sum_prod_type,Fin.sum_univ_three,weight,tally]

def someSite (f : Site → Bool) := (f 0 || f 1) || f 2

def everySite (f : Site → Bool) := (f 0 && f 1) && f 2

theorem some_iff (f : Site → Bool) : someSite f = true ↔ ∃ i, f i = true := by
  simp only [someSite,Bool.or_eq_true]
  constructor
  · rintro ((h|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨i,h⟩
    fin_cases i
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

theorem every_iff (f : Site → Bool) : everySite f = true ↔ ∀ i, f i = true := by
  simp only [everySite,Bool.and_eq_true]
  refine ⟨fun h i => ?_,fun h => ⟨⟨h 0,h 1⟩,h 2⟩⟩
  fin_cases i
  · exact h.1.1
  · exact h.1.2
  · exact h.2

end FiniteRelation

end
end WSA
