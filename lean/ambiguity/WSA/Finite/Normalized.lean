import WSA.Finite.Books

/-! Normalize the three rank levels and retain separation marks only inside each level. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace FiniteTable

open FiniteRelation

def reduce (r : Three Site) (u : Row) : Row :=
  (u.1 && r.1 == r.2.1, u.2.1 && r.1 == r.2.2, u.2.2 && r.2.1 == r.2.2)

theorem reduce_iff (r : Three Site) (u : Row) (i j : Site) :
    pairSet (reduce r u) i j ↔ pairSet u i j ∧ get r i = get r j := by
  have t (b : Bool) (x y : Site) : (b && x == y) = true ↔ b = true ∧ x = y := by simp
  have v (b : Bool) (x y : Site) : (b && x == y) = true ↔ b = true ∧ y = x := by
    rw [t,eq_comm (a := x)]
  have w (x : Site) : false = true ↔ false = true ∧ x = x := by simp
  fin_cases i <;> fin_cases j
  · exact w r.1
  · exact t u.1 r.1 r.2.1
  · exact t u.2.1 r.1 r.2.2
  · exact v u.1 r.1 r.2.1
  · exact w r.2.1
  · exact t u.2.2 r.2.1 r.2.2
  · exact v u.2.1 r.1 r.2.2
  · exact v u.2.2 r.2.1 r.2.2
  · exact w r.2.2

def chooseLabels (r : Three Site) := rowList.map fun u => (r,reduce r u)

def orders : List (Three Site) :=
  [(0,0,0),(0,0,1),(0,1,0),(1,0,0),(0,1,1),(1,0,1),(1,1,0),
   (0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]

def sortedLabels : List (Three Site × Row) :=
  [((0,0,0),(true,true,true)),
   ((0,0,0),(true,true,false)),
   ((0,0,0),(true,false,true)),
   ((0,0,0),(true,false,false)),
   ((0,0,0),(false,true,true)),
   ((0,0,0),(false,true,false)),
   ((0,0,0),(false,false,true)),
   ((0,0,0),(false,false,false)),
   ((0,0,1),(true,false,false)),
   ((0,0,1),(false,false,false)),
   ((0,1,0),(false,true,false)),
   ((0,1,0),(false,false,false)),
   ((1,0,0),(false,false,true)),
   ((1,0,0),(false,false,false)),
   ((0,1,1),(false,false,true)),
   ((0,1,1),(false,false,false)),
   ((1,0,1),(false,true,false)),
   ((1,0,1),(false,false,false)),
   ((1,1,0),(true,false,false)),
   ((1,1,0),(false,false,false)),
   ((0,1,2),(false,false,false)),
   ((0,2,1),(false,false,false)),
   ((1,0,2),(false,false,false)),
   ((1,2,0),(false,false,false)),
   ((2,0,1),(false,false,false)),
   ((2,1,0),(false,false,false))]

theorem label_mem (s : Three Site) (u : Row) (m : s ∈ orders) :
    (s,reduce s u) ∈ sortedLabels := by
  have t : orders.all (fun r => (chooseLabels r).all sortedLabels.contains) = true := by
    decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp t s m)
    _ (List.mem_map.mpr ⟨u,all_rows _,rfl⟩))

def sameOrder (r s : Three Site) := everySite fun i => everySite fun j =>
  decide ((get r i ≤ get r j) ↔ (get s i ≤ get s j))

theorem normal (r : Three Site) :
    ∃ s ∈ orders, ∀ i j, get r i ≤ get r j ↔ get s i ≤ get s j := by
  have t : rankList.all (fun a => orders.any (sameOrder a)) = true := by decide +kernel
  have v := List.all_eq_true.mp t r (by
    exact triples_full (by intro i; fin_cases i <;> decide) r)
  simp only [sameOrder,List.any_eq_true,every_iff,decide_eq_true_eq] at v
  exact v

theorem reduced (r : Three Site) (u : Row) :
    ∃ z ∈ sortedLabels, ∀ X, checkLabel X (r,u) = true → checkLabel X z = true := by
  obtain ⟨s,m,t⟩ := normal r
  refine ⟨(s,reduce s u),?_,fun X h => ?_⟩
  · exact label_mem s u m
  · obtain ⟨a,p⟩ := (label_iff _ _).mp h
    apply (label_iff _ _).mpr
    have e (i j : Site) : get r i = get r j ↔ get s i = get s j := by
      rw [le_antisymm_iff,le_antisymm_iff,t,t]
    refine ⟨fun i j g => (t i j).mp (a i j g),?_⟩
    intro i j k l x y b
    change sem X i k ∧ get s i = get s k at x
    change sem X j l ∧ get s j = get s l at y
    have v := p i j k l ⟨x.1,(e i k).mpr x.2⟩ ⟨y.1,(e j l).mpr y.2⟩
    apply (reduce_iff _ _ _ _).mpr
    rcases b with b|b
    · exact ⟨v (Or.inl b),x.2.symm.trans ((congrArg (get s) b.1).trans y.2)⟩
    · have h := (reduce_iff _ _ _ _).mp b
      exact ⟨v (Or.inr h.1),x.2.symm.trans (h.2.trans y.2)⟩

def compact (X : Grid) := pack (checkLabel X) sortedLabels

theorem compact_iff (X Y : Grid) : (compact X &&& compact Y) ≠ 0 ↔ Within (table X Y) := by
  rw [← local_iff,insideCode,insideCode,compact,compact,pack_iff,pack_iff]
  constructor
  · rintro ⟨z,_,a,b⟩
    exact ⟨z,all_labels z,a,b⟩
  · rintro ⟨⟨r,u⟩,_,a,b⟩
    obtain ⟨z,m,t⟩ := reduced r u
    exact ⟨z,m,t X a,t Y b⟩

theorem compact_count :
    (selected Within).card = coincidences (book compact) (book compact) :=
  (matching Within _ compact_iff).symm

end FiniteTable

end
end WSA
