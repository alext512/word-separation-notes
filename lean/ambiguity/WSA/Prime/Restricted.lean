import WSA.Prime.Dominance

/-! The family with a local support budget is stable under conjugation. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Jordan

variable {p m t : ℕ} [Fact p.Prime] {Q : Type} [Fintype Q] [DecidableEq Q]
  {C H K : Set (Perm Q)} {x y : Q} {g a : Perm Q}

def localSize (K : Set (Perm Q)) (x : Q) (g : Perm Q) :=
  (g.support ∩ area K x).card

def limited (C K : Set (Perm Q)) (x : Q) (t : ℕ) : Set (Perm Q) :=
  {a | a ∈ C ∧ (∀ y, Linked K y (a y)) ∧ localSize K x a ≤ t}

omit [Fact p.Prime] in
theorem local_conj (move : ∀ y, Linked K y (g y)) :
    localSize K x (g*a*g⁻¹) = localSize K x a := by
  unfold localSize
  rw [Perm.support_conj]
  have e : (a.support.map g.toEmbedding ∩ area K x) =
      (a.support ∩ area K x).map g.toEmbedding := by
    ext z
    constructor
    · intro l
      obtain ⟨i,r⟩ := mem_inter.mp l
      obtain ⟨y,h,rfl⟩ := mem_map.mp i
      exact mem_map.mpr ⟨y,mem_inter.mpr ⟨h,
        mem_area.mpr ((mem_area.mp r).trans (move _).symm)⟩,rfl⟩
    · intro l
      obtain ⟨y,h,rfl⟩ := mem_map.mp l
      obtain ⟨i,r⟩ := mem_inter.mp h
      exact mem_inter.mpr ⟨mem_map.mpr ⟨_,i,rfl⟩,mem_area.mpr ((mem_area.mp r).trans (move _))⟩
  rw [e,card_map]

omit [Fact p.Prime] in
theorem Family.limit_conj (h : Family p m C) (i : g ∈ C) (move : ∀ y, Linked K y (g y))
    (j : a ∈ limited C K x t) : g*a*g⁻¹ ∈ limited C K x t := by
  refine ⟨h.closed _ i _ j.1,fun y => ?_,by rw [local_conj move]; exact j.2.2⟩
  have b : Linked K y (g⁻¹ y) := by simpa using (move (g⁻¹ y)).symm
  exact b.trans ((j.2.1 _).trans (move _))

omit [Fact p.Prime] in
theorem Family.limit (h : Family p m C) (K : Set (Perm Q)) (x : Q) (t : ℕ) :
    Family p m (limited C K x t) :=
  ⟨h.odd,h.few,fun a i => h.order a i.1,fun a i => h.bound a i.1,
    fun _ i _ j => h.limit_conj i.1 i.2.1 j⟩

omit [Fact p.Prime] in
theorem limited_sub (sub : H ⊆ C) (le : H ⊆ K) (x : Q) :
    H ⊆ limited C K x (used H ∩ area K x).card := by
  intro a i
  exact ⟨sub i,Linked.step (le i),card_le_card (inter_subset_inter (support_sub i) (Subset.refl _))⟩

omit [Fact p.Prime] [DecidableEq Q] in
theorem area_link {a : Perm Q} (f : ∀ y, Linked K y (a y)) (sub : H ⊆ K) :
    area (insert a H) x ⊆ area K x := by
  intro z l
  refine mem_area.mpr (((mem_area.mp l) _ ?_).mp (Linked.refl _ _))
  rintro g (rfl|i) q
  · exact ⟨fun h => h.trans (f _),fun h => h.trans (f _).symm⟩
  · exact Linked.stable K x _ (sub i) q

theorem Family.more_economical (h : Family p m C) (sub : H ⊆ C) (i : g ∈ C)
    (k : Best p C H g) (u : x ∈ used H) (join : Joins p H x g)
    (bad : ¬ Sparse p H g) : ∃ a ∈ C, Joins p H x a ∧
      (newSites H a).card ≤ (newSites H g).card ∧
      localSize (insert a H) x a < localSize (insert g H) x g := by
  let K := insert g H
  let t := (used H ∩ area K x).card
  let L := limited C K x t
  have s : H ⊆ L := limited_sub sub (Set.subset_insert _ _) _
  obtain ⟨z,v,lk,ne⟩ := join.other
  have l : Linked L x z := by
    have big := (h.few.trans_le (h.large sub u)).trans_le (card_le_card (area_mono s _))
    apply h.dominates i big (Set.subset_insert _ _) (Set.mem_insert _ _) (j := 1) one_ne_zero _
      (lk.mono (Set.insert_subset (Set.mem_insert _ _) (s.trans (Set.subset_insert _ _))))
    intro y z _ _ r
    rw [rot_one]
    exact r.conj (fun a e => h.limit_conj i (Linked.step (Set.mem_insert g H)) e)
  obtain ⟨a,b,c⟩ := (h.limit K x t).join s u v l ne
  refine ⟨_,b.1,c,card_le_card ?_,?_⟩
  · intro y w
    obtain ⟨r,o⟩ := mem_sdiff.mp w
    have uy := (b.2.1 y).used_of_ne (Ne.symm (Perm.mem_support.mp r))
    rw [show K = insert g H from rfl,used_insert] at uy
    exact mem_sdiff.mpr ⟨(mem_union.mp uy).resolve_left o,o⟩
  · apply lt_of_le_of_lt _ (h.expensive sub i k u join bad)
    refine le_trans ?_ b.2.2
    exact card_le_card (inter_subset_inter (Subset.refl _)
      (area_link b.2.1 (Set.subset_insert g H)))

theorem Family.sparse_join (h : Family p m C) (sub : H ⊆ C)
    (u : x ∈ used H) (v : y ∈ used H) (l : Linked C x y) (n : ¬ Linked H x y) :
    ∃ a ∈ C, ∃ z ∈ used H, Joins p H z a ∧ Sparse p H a := by
  let P (b : Q × Perm Q) := b.1 ∈ used H ∧ b.2 ∈ C ∧ Joins p H b.1 b.2
  obtain ⟨a,i,j⟩ := h.join sub u v l n
  obtain ⟨b,w,k⟩ := least_cost P (fun z => (newSites H z.2).card) ⟨(x,a),u,i,j⟩
  let R (d : Q × Perm Q) := P d ∧ (newSites H d.2).card ≤ (newSites H b.2).card
  obtain ⟨⟨z,g⟩,⟨⟨uz,ig,jg⟩,best⟩,small⟩ := least_cost R
    (fun d => localSize (insert d.2 H) d.1 d.2) ⟨b,w,le_rfl⟩
  have min : Best p C H g := fun f t r s a => best.trans (k (r,f) ⟨s,t,a⟩)
  refine ⟨_,ig,_,uz,jg,?_⟩
  by_contra e
  obtain ⟨f,t,r,sites,better⟩ := h.more_economical sub ig min uz jg e
  exact not_lt.mpr (small (z,f) ⟨⟨uz,t,r⟩,sites.trans best⟩) better

end Jordan

end
end WSA
