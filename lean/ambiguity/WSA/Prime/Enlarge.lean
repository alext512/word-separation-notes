import WSA.Prime.Restricted
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Consolidating prime cycles into one transitive set at a cost of at most the square of their number. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Jordan

variable {p m : ℕ} [Fact p.Prime] {Q : Type} [Fintype Q] [DecidableEq Q]
  {C H K : Set (Perm Q)} {x y : Q} {g : Perm Q}

def parts (H : Set (Perm Q)) : Finset (Finset Q) := (used H).image (area H)

omit [Fact p.Prime] in
theorem part_mem (a : x ∈ used H) : area H x ∈ parts H := mem_image.mpr ⟨_,a,rfl⟩

omit [Fact p.Prime] in
theorem part_size (H : Set (Perm Q)) : ∑ D ∈ parts H, D.card = (used H).card := by
  have dis : (↑(parts H) : Set (Finset Q)).PairwiseDisjoint id := by
    intro A a B b e
    obtain ⟨x,_,rfl⟩ := mem_image.mp a
    obtain ⟨y,_,rfl⟩ := mem_image.mp b
    apply disjoint_left.mpr
    intro z h k
    exact e (area_eq ((mem_area.mp h).trans (mem_area.mp k).symm))
  have cov : (parts H).biUnion id = used H := by
    ext x
    constructor
    · intro v
      obtain ⟨A,t,i⟩ := mem_biUnion.mp v
      obtain ⟨y,k,rfl⟩ := mem_image.mp t
      exact area_used k i
    · intro a
      exact mem_biUnion.mpr ⟨_,part_mem a,self_area _ _⟩
  exact (card_biUnion dis).symm.trans (congrArg Finset.card cov)

theorem Family.num (h : Family p m C) (sub : H ⊆ C) :
    (parts H).card * p ≤ (used H).card := by
  have l : ∑ _ ∈ parts H, p ≤ ∑ D ∈ parts H, D.card := by
    apply sum_le_sum
    intro D i
    obtain ⟨x,b,rfl⟩ := mem_image.mp i
    exact h.large sub b
  simpa only [sum_const,smul_eq_mul,part_size] using l

omit [Fact p.Prime] in
theorem lift_part (sub : H ⊆ K) (x : Q) : (area H x).biUnion (area K) = area K x := by
  ext y
  constructor
  · intro l
    obtain ⟨z,a,b⟩ := mem_biUnion.mp l
    exact mem_area.mpr (((mem_area.mp a).mono sub).trans (mem_area.mp b))
  exact fun l => mem_biUnion.mpr ⟨_,self_area _ _,l⟩

theorem Family.decreases (h : Family p m C) (i : g ∈ C)
    (u : x ∈ used H) (join : Joins p H x g) (s : Sparse p H g) :
    (parts (insert g H)).card < (parts H).card := by
  let K := insert g H
  let f (D : Finset Q) := D.biUnion (area K)
  have sub : H ⊆ K := Set.subset_insert _ _
  have ev (z : Q) : f (area H z) = area K z := lift_part sub _
  have le : parts K ⊆ (parts H).image f := by
    intro D r
    obtain ⟨z,b,rfl⟩ := mem_image.mp r
    obtain ⟨j,t,_⟩ := s.both (h.order _ i) h.odd b b
    have d : Linked K z (rot g j z) := Linked.pow (Set.mem_insert _ _) _ _
    exact mem_image.mpr ⟨_,part_mem t,(ev _).trans (area_eq d.symm)⟩
  obtain ⟨z,v,a,d⟩ := join.other
  apply lt_of_le_of_lt (card_le_card le)
  apply lt_of_le_of_ne card_image_le
  intro eq
  have e := card_image_iff.mp eq (part_mem u) (part_mem v)
    ((ev _).trans ((area_eq a).trans (ev _).symm))
  exact d (mem_area.mp (e.symm ▸ self_area H z))

theorem Sparse.cost (s : Sparse p H g) (ord : g^p = 1) (bound : g.support.card ≤ m*p) :
    (used (insert g H)).card ≤ (used H).card + m := by
  rw [used_insert,← union_sdiff_self_eq_union]
  exact (card_union_le _ _).trans (Nat.add_le_add_left (s.card ord bound) _)

omit [Fact p.Prime] [DecidableEq Q] in
def Connected (H : Set (Perm Q)) : Prop :=
  ∀ x ∈ used H, ∀ y ∈ used H, Linked H x y

theorem Family.one_orbit (h : Family p m C) (link : Connected C) (i : g ∈ C) :
    ∃ H ⊆ C, g ∈ H ∧ Connected H ∧ (used H).card ≤ m*p + m*m := by
  let P (H : Set (Perm Q)) :=
    H ⊆ C ∧ g ∈ H ∧ (used H).card + (parts H).card*m ≤ m*p + m*m
  have init : P {g} := by
    have a : ({g} : Set (Perm Q)) ⊆ C := Set.singleton_subset_iff.mpr i
    have b : used {g} = g.support := by ext; simp [Perm.mem_support]
    have r : (used {g}).card ≤ m*p := b ▸ h.bound g i
    have w := Nat.le_of_mul_le_mul_right ((h.num a).trans r) (Fact.out : p.Prime).pos
    exact ⟨a,Set.mem_singleton g,Nat.add_le_add r (Nat.mul_le_mul_right _ w)⟩
  obtain ⟨H,⟨sub,ig,bd⟩,minimal⟩ := least_cost P (fun K => (parts K).card) ⟨_,init⟩
  refine ⟨_,sub,ig,?_,by omega⟩
  intro x u y v
  by_contra e
  obtain ⟨a,t,z,w,j,s⟩ := h.sparse_join sub u v (link _ (used_mono sub u) _ (used_mono sub v)) e
  have d := h.decreases t w j s
  apply not_lt.mpr (minimal (insert a H) ?_) d
  refine ⟨Set.insert_subset t sub,Set.mem_insert_of_mem _ ig,?_⟩
  have f := s.cost (h.order _ t) (h.bound _ t)
  have k := Nat.mul_le_mul_right m (show (parts (insert a H)).card+1 ≤ (parts H).card from d)
  rw [Nat.succ_mul] at k
  omega

end Jordan

end
end WSA
