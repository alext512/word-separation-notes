import WSA.Finite.Unique
import WSA.Finite.Products
import WSA.Finite.Pack

/-! Each relation gets two finite sets of certificates. Compare the sets for the two letters. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace FiniteTable
open FiniteRelation

def mark (u : Row) (i j : Site) :=
  match i.val, j.val with
  | 0,1 | 1,0 => u.1
  | 0,2 | 2,0 => u.2.1
  | 1,2 | 2,1 => u.2.2
  | _,_ => false

def pairSet (u : Row) : Rel Site := fun i j => mark u i j = true

theorem pair_irr (u : Row) : Irreflexive (pairSet u) := by
  intro i
  fin_cases i <;> exact Bool.false_ne_true

theorem pair_sym (u : Row) : Symmetric (pairSet u) := by
  intro i j
  fin_cases i <;> fin_cases j <;> exact id

theorem row_encoding {R : Rel Site} (a : Irreflexive R) (s : Symmetric R) :
    ∃ u, pairSet u = R := by
  refine ⟨(decide (R 0 1),decide (R 0 2),decide (R 1 2)),?_⟩
  have t (i j : Site) : R i j ↔ R j i := ⟨fun p => s p,fun p => s p⟩
  funext i j
  apply propext
  fin_cases i <;> fin_cases j
  · exact iff_of_false Bool.false_ne_true (a _)
  · exact decide_eq_true_iff
  · exact decide_eq_true_iff
  · exact decide_eq_true_iff.trans (t 0 1)
  · exact iff_of_false Bool.false_ne_true (a _)
  · exact decide_eq_true_iff
  · exact decide_eq_true_iff.trans (t 0 2)
  · exact decide_eq_true_iff.trans (t 1 2)
  · exact iff_of_false Bool.false_ne_true (a _)

def arrow (a b : Bool) := !a || b

theorem arrow_iff (a b : Bool) :
    arrow a b = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

def stable (X : Grid) (u : Row) := everySite fun i => everySite fun j =>
  everySite fun k => everySite fun l =>
    arrow (entry X i k) (arrow (entry X j l)
      (arrow ((decide (i = j) && decide (k ≠ l)) || mark u i j) (mark u k l)))

theorem stable_iff (X : Grid) (u : Row) :
    stable X u = true ↔ Preserves (pairSet u) (sem X) := by
  simp only [stable,every_iff,arrow_iff,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    read_iff,Preserves,pairSet]

def rises (X : Grid) (r : Three Site) := everySite fun i => everySite fun j =>
  arrow (entry X i j) (decide (get r i ≤ get r j))

theorem rises_iff (X : Grid) (r : Three Site) :
    rises X r = true ↔ Rises (get r) (sem X) := by
  simp only [rises,every_iff,arrow_iff,read_iff,decide_eq_true_eq,Rises]

def subgrid (X : Grid) (r : Three Site) :=
  matrix fun i j => entry X i j && decide (get r i = get r j)

theorem subgrid_eq (X : Grid) (r : Three Site) :
    sem (subgrid X r) = level (get r) (sem X) := by
  funext i j
  apply propext
  rw [← read_iff,subgrid,at_matrix,Bool.and_eq_true,read_iff,decide_eq_true_eq]
  rfl

def checkLabel (X : Grid) (z : Three Site × Row) :=
  rises X z.1 && stable (subgrid X z.1) z.2

theorem label_iff (X : Grid) (z : Three Site × Row) :
    checkLabel X z = true ↔ Rises (get z.1) (sem X) ∧
      Preserves (pairSet z.2) (level (get z.1) (sem X)) := by
  rw [checkLabel,Bool.and_eq_true,rises_iff,stable_iff,subgrid_eq]

def table (X Y : Grid) : Tab Site := fun b => if b then sem Y else sem X

def wholeCode (X : Grid) := pack (stable X) rowList
def insideCode (X : Grid) := pack (checkLabel X) labels

theorem global_iff (X Y : Grid) :
    (wholeCode X &&& wholeCode Y) ≠ 0 ↔ EU (table X Y) := by
  rw [wholeCode,wholeCode,pack_iff,unique_iff]
  constructor
  · rintro ⟨u,_,a,b⟩
    refine ⟨pairSet u,pair_irr _,pair_sym _,?_⟩
    intro bit
    cases bit
    · exact (stable_iff _ _).mp a
    · exact (stable_iff _ _).mp b
  · rintro ⟨R,a,s,h⟩
    obtain ⟨u,rfl⟩ := row_encoding a s
    exact ⟨u,all_rows u,(stable_iff _ _).mpr (h false),(stable_iff _ _).mpr (h true)⟩

theorem local_iff (X Y : Grid) :
    (insideCode X &&& insideCode Y) ≠ 0 ↔ Within (table X Y) := by
  rw [insideCode,insideCode,pack_iff,within_certificate,Fintype.card_fin]
  constructor
  · rintro ⟨⟨r,u⟩,_,a,b⟩
    refine ⟨get r,pairSet u,pair_irr _,pair_sym _,?_⟩
    intro bit
    cases bit
    · exact (label_iff _ _).mp a
    · exact (label_iff _ _).mp b
  · rintro ⟨r,R,a,s,h⟩
    obtain ⟨u,rfl⟩ := row_encoding a s
    have d : get (make r) = r := funext (at_make _)
    refine ⟨(make r,u),all_labels _,(label_iff _ _).mpr ?_,(label_iff _ _).mpr ?_⟩
    · simp only [d]
      exact h false
    · simp only [d]
      exact h true

end FiniteTable

end
end WSA
