import WSA.Finite.Pad
import WSA.Finite.Books

/-! Labelled tables of smaller sizes are represented without multiplicity by a blank tail. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace FiniteTable
open Finset FiniteRelation

variable {n : ℕ}

def given (V : Edges (Fin n) × Edges (Fin n)) : Tab (Fin n) :=
  fun b => if b then rel V.2 else rel V.1

def tested (n : ℕ) (p : Tab (Fin n) → Prop) :
    Finset (Edges (Fin n) × Edges (Fin n)) := univ.filter (fun z => p (given z))

def blank (n : ℕ) (X : Grid) := everySite fun i => everySite fun j =>
  arrow (entry X i j) (decide (i.val < n ∧ j.val < n))

theorem blank_iff (n : ℕ) (X : Grid) :
    blank n X = true ↔ ∀ i j, sem X i j → i.val < n ∧ j.val < n := by
  simp only [blank,every_iff,arrow_iff,read_iff,decide_eq_true_eq]

def edgeMap (h : n ≤ 3) : (Fin n × Fin n) ↪ (Site × Site) :=
  (Fin.castLEEmb h).prodMap (Fin.castLEEmb h)

def includeGrid (h : n ≤ 3) (X : Edges (Fin n)) := gridEquiv.symm (X.map (edgeMap h))

theorem edges_include (h : n ≤ 3) (X : Edges (Fin n)) :
    edges (includeGrid h X) = X.map (edgeMap h) := gridEquiv.apply_symm_apply _

theorem include_inj (h : n ≤ 3) : Function.Injective (includeGrid h) :=
  gridEquiv.symm.injective.comp (map_injective _)

theorem include_range (h : n ≤ 3) (X : Edges (Fin n)) {i j : Site}
    (m : sem (includeGrid h X) i j) :
    ∃ k l, Fin.castLEEmb h k = i ∧ Fin.castLEEmb h l = j := by
  rw [sem,rel,edges_include] at m
  obtain ⟨⟨k,l⟩,_,e⟩ := mem_map.mp m
  exact ⟨k,l,congrArg Prod.fst e,congrArg Prod.snd e⟩

theorem include_rel (h : n ≤ 3) (X : Edges (Fin n)) (i j : Fin n) :
    sem (includeGrid h X) (Fin.castLEEmb h i) (Fin.castLEEmb h j) ↔ rel X i j := by
  rw [sem,rel,edges_include]
  exact mem_map' (f := edgeMap h) (a := (i,j))

theorem include_blank (h : n ≤ 3) (X : Edges (Fin n)) : blank n (includeGrid h X) = true := by
  rw [blank_iff]
  intro i j m
  obtain ⟨k,l,rfl,rfl⟩ := include_range h X m
  exact ⟨k.isLt,l.isLt⟩

theorem include_all (h : n ≤ 3) {X : Grid} (b : blank n X = true) :
    ∃ S, includeGrid h S = X := by
  let S := univ.filter (fun u : Fin n × Fin n => edgeMap h u ∈ edges X)
  refine ⟨S,gridEquiv.injective ?_⟩
  change edges (includeGrid h S) = edges X
  rw [edges_include]
  ext ⟨i,j⟩
  constructor
  · intro m
    obtain ⟨u,t,e⟩ := mem_map.mp m
    exact e ▸ (mem_filter.mp t).2
  · intro m
    obtain ⟨a,c⟩ := (blank_iff _ _).mp b i j m
    exact mem_map.mpr ⟨(⟨i.val,a⟩,⟨j.val,c⟩),mem_filter.mpr ⟨mem_univ _,m⟩,rfl⟩

def spread (h : n ≤ 3) (z : Edges (Fin n) × Edges (Fin n)) : Grid × Grid :=
  (includeGrid h z.1,includeGrid h z.2)

theorem spread_inj (h : n ≤ 3) : Function.Injective (spread h) :=
  fun _ _ e => Prod.ext (include_inj h (congrArg Prod.fst e)) (include_inj h (congrArg Prod.snd e))

theorem embedding (h : n ≤ 3) (z : Edges (Fin n) × Edges (Fin n)) :
    Extends (Fin.castLEEmb h) (given z) (table (spread h z).1 (spread h z).2) := by
  constructor
  · intro b i j
    cases b
    · exact include_rel h z.1 i j
    · exact include_rel h z.2 i j
  · intro b i j m
    cases b
    · exact include_range h z.1 m
    · exact include_range h z.2 m

def padded (n : ℕ) (P : Tab Site → Prop) := univ.filter (fun z : Grid × Grid =>
  blank n z.1 = true ∧ blank n z.2 = true ∧ P (table z.1 z.2))

theorem padded_count (h : n ≤ 3) (P : Tab Site → Prop) (p : Tab (Fin n) → Prop)
    (test : ∀ T U, Extends (Fin.castLEEmb h) T U → (P U ↔ p T)) :
    (tested n p).card = (padded n P).card := by
  have a : (tested n p).image (spread h) = padded n P := by
    ext z
    simp only [mem_image,tested,mem_filter,mem_univ,true_and,padded]
    constructor
    · rintro ⟨v,m,rfl⟩
      exact ⟨include_blank h _,include_blank h _,(test _ _ (embedding h v)).mpr m⟩
    · rintro ⟨l,r,g⟩
      obtain ⟨X,x⟩ := include_all h l
      obtain ⟨Y,y⟩ := include_all h r
      have e : spread h (X,Y) = z := Prod.ext x y
      refine ⟨(X,Y),(test _ _ (embedding h _)).mp ?_,e⟩
      rwa [e]
  rw [← a,card_image_of_injective _ (spread_inj h)]

end FiniteTable

end
end WSA
