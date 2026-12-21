import WSA.Delete
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Counting strict inclusions in Lemma 3 by the exact interval of permitted second relations. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace FiniteRelation
open Finset

section
variable {α : Type} [Fintype α] [DecidableEq α]

def band (U V : Finset α) : Finset (Finset α) := univ.filter (fun S => U ⊆ S ∧ S ⊆ V)

theorem band_size {U V : Finset α} (h : U ⊆ V) :
    (band U V).card = 2^(V.card - U.card) := by
  have inv (T : Finset α) (m : T ∈ (V \ U).powerset) : (T ∪ U) \ U = T := by
    ext x
    rw [mem_sdiff,mem_union]
    exact ⟨fun p => p.1.resolve_right p.2,
      fun a => ⟨Or.inl a,(mem_sdiff.mp ((mem_powerset.mp m) a)).2⟩⟩
  have inj : Set.InjOn (fun T => T ∪ U) (↑(V \ U).powerset : Set (Finset α)) := by
    intro S a T b e
    exact (inv S a).symm.trans ((congrArg (fun W => W \ U) e).trans (inv T b))
  have eq : band U V = (V \ U).powerset.image (fun T => T ∪ U) := by
    ext T
    simp only [band,mem_filter,mem_univ,true_and,mem_image,mem_powerset]
    constructor
    · rintro ⟨l,r⟩
      exact ⟨T \ U,sdiff_subset_sdiff r (Subset.refl _),sdiff_union_of_subset l⟩
    · rintro ⟨S,m,rfl⟩
      exact ⟨subset_union_right,union_subset (m.trans sdiff_subset) h⟩
  rw [eq,card_image_of_injOn inj,card_powerset,card_sdiff h]

end

abbrev Edges (Q : Type) := Finset (Q × Q)

variable {Q : Type} [Fintype Q] [DecidableEq Q] {i j : Q} {X Y : Edges Q} {n : ℕ}

def rel (X : Edges Q) : Rel Q := fun i j => (i,j) ∈ X

def must (X : Edges Q) : Edges Q :=
  univ.filter (fun e => rel X e.1 e.2 ∧ ∃ k, rp (rel X) k e.2 e.1)

def test (n : ℕ) (X Y : Edges Q) := rp (rel X) n ⨾ rel Y ⨾ rp (rel X) (2*n^2)

def allow (n : ℕ) (X : Edges Q) : Edges Q := univ.filter (fun e =>
  ∀ a b, rp (rel X) n a e.1 → rp (rel X) (2*n^2) e.2 b → test n X X a b)

omit [DecidableEq Q] in
theorem mem_allow : (i,j) ∈ allow n X ↔
    ∀ a b, rp (rel X) n a i → rp (rel X) (2*n^2) j b → test n X X a b := by
  simp only [allow,mem_filter,mem_univ,true_and]

omit [DecidableEq Q] in
theorem short_path {R : Rel Q} (h : ∃ k, rp R k i j) :
    ∃ k < Fintype.card Q, rp R k i j := by
  obtain ⟨k,g,a⟩ := least_nat h
  refine ⟨k,?_,g⟩
  by_contra! e
  obtain ⟨t,p,_,b,s⟩ := shorten le_rfl g (d := 1) (by omega)
  have := a _ s
  omega

omit [DecidableEq Q] in
theorem mandatory : OnCycle (rel X) (rel Y) ↔ must X ⊆ Y := by
  constructor
  · intro h
    rintro ⟨i,j⟩ b
    obtain ⟨_,w,r⟩ := mem_filter.mp b
    exact h i j w r
  · exact fun h i j w r => h (mem_filter.mpr ⟨mem_univ (i,j),w,r⟩)

omit [DecidableEq Q] in
theorem permitted : test n X Y ≤ test n X X ↔ Y ⊆ allow n X := by
  constructor
  · intro h
    rintro ⟨i,j⟩ m
    exact mem_filter.mpr ⟨mem_univ _,fun a b p q => h a b ⟨i,p,j,m,q⟩⟩
  · rintro h a b ⟨i,p,j,m,q⟩
    exact (mem_filter.mp (h m)).2 a b p q

omit [DecidableEq Q] in
theorem nested (n : ℕ) (X : Edges Q) : must X ⊆ allow n X := by
  have m : must X ⊆ X := fun _ h => (mem_filter.mp h).2.1
  exact m.trans (permitted.mp le_rfl)

def eligible (X : Edges Q) := univ.filter (fun Y : Edges Q => OnCycle (rel X) (rel Y))

def proper (n : ℕ) (X : Edges Q) := univ.filter (fun Y : Edges Q =>
  OnCycle (rel X) (rel Y) ∧ test n X X < test n X Y)

theorem eligible_count (X : Edges Q) :
    (eligible X).card = 2^((Fintype.card Q)^2 - (must X).card) := by
  have e : eligible X = band (must X) univ := by ext; simp [eligible,band,mandatory]
  rw [e,band_size (subset_univ _),card_univ,Fintype.card_prod,pow_two]

theorem proper_count (X : Edges Q) (h : Fintype.card Q ≤ n) :
    (proper n X).card = (eligible X).card - 2^((allow n X).card - (must X).card) := by
  have d : band (must X) (allow n X) ⊆ eligible X := by
    intro Y m
    exact mem_filter.mpr ⟨mem_univ _,mandatory.mpr (mem_filter.mp m).2.1⟩
  have e : proper n X = eligible X \ band (must X) (allow n X) := by
    ext Y
    simp only [proper,eligible,band,mem_filter,mem_sdiff,mem_univ,true_and,← mandatory,
      ← permitted]
    refine and_congr_right fun m => ?_
    have v : test n X X ≤ test n X Y := Removal.directed h m
    simp only [m,true_and]
    exact ⟨not_le_of_gt,fun l => lt_of_le_of_ne v (fun e => l e.ge)⟩
  rw [e,card_sdiff d,band_size (nested _ _)]

def allPairs (Q : Type) [Fintype Q] [DecidableEq Q] : Finset (Edges Q × Edges Q) :=
  univ.filter (fun z => OnCycle (rel z.1) (rel z.2))

def strictPairs (Q : Type) [Fintype Q] [DecidableEq Q] (n : ℕ) : Finset (Edges Q × Edges Q) :=
  univ.filter (fun z => OnCycle (rel z.1) (rel z.2) ∧ test n z.1 z.1 < test n z.1 z.2)

theorem all_card (Q : Type) [Fintype Q] [DecidableEq Q] :
    (allPairs Q).card = ∑ X : Edges Q, (eligible X).card := by
  simp only [allPairs,eligible,card_filter,Fintype.sum_prod_type]

theorem strict_card (Q : Type) [Fintype Q] [DecidableEq Q] (n : ℕ) :
    (strictPairs Q n).card = ∑ X : Edges Q, (proper n X).card := by
  simp only [strictPairs,proper,card_filter,Fintype.sum_prod_type]

end FiniteRelation

end
end WSA
