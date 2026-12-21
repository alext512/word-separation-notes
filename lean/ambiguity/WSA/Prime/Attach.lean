import WSA.Prime.Escape

/-! Transporting a joining cycle past a sparse enlargement. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Jordan

variable {p m : ℕ} [Fact p.Prime] {Q : Type} [Fintype Q] [DecidableEq Q]
  {C H : Set (Perm Q)} {x y : Q} {g : Perm Q}

omit [Fact p.Prime] [DecidableEq Q] in
theorem rot_used (j : ZMod p) (h : x ∈ used (insert g H)) :
    rot g j x ∈ used (insert g H) := by
  apply area_used h
  exact mem_area.mpr (Linked.pow (Set.mem_insert _ _) _ _)

theorem Sparse.both (s : Sparse p H g) (ord : g^p = 1) (odd : 2 < p)
    (u : x ∈ used (insert g H)) (v : y ∈ used (insert g H)) :
    ∃ j : ZMod p, rot g j x ∈ used H ∧ rot g j y ∈ used H := by
  let bad (z : Q) := univ.filter (fun i : ZMod p => rot g i z ∉ used H)
  have miss (z : Q) (w : z ∈ used (insert g H)) (i) (t : i ∈ bad z) :
      rot g i z ∈ newSites H g := by
    have d := rot_used i w
    rw [used_insert] at d
    have q := (mem_filter.mp t).2
    exact mem_sdiff.mpr ⟨(mem_union.mp d).resolve_left q,q⟩
  have bound (z : Q) (w : z ∈ used (insert g H)) : (bad z).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    exact Classical.byContradiction fun e => s _ (sub_ne_zero.mpr e)
      ⟨_,miss z w _ hj,by rw [rot_sub ord]; exact miss z w _ hi⟩
  have small : (bad x ∪ bad y).card < p :=
    lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add (bound x u) (bound y v))) odd
  by_contra! e
  have q : univ ⊆ bad x ∪ bad y := by
    intro i _
    simp only [mem_union,bad,mem_filter,mem_univ,true_and]
    exact or_iff_not_imp_left.mpr fun h => e _ (not_not.mp h)
  have d := card_le_card q
  rw [card_univ,ZMod.card] at d
  exact not_lt.mpr d small

omit [Fintype Q] [DecidableEq Q] in
theorem Linked.insert (h : Linked H x y) (g : Perm Q) : Linked (insert g H) x y :=
  h.mono (Set.subset_insert _ _)

theorem insert_old (ord : g^p = 1) (avoid : ¬ Joins p H x g)
    (v : y ∈ used H) (r : Linked (insert g H) x y) : Linked H x y := by
  let P (z : Q) := ∃ i ∈ area H x, Along p g i z
  have old {z} (u : z ∈ used H) : P z ↔ Linked H x z := by
    refine ⟨?_,fun t => ⟨_,mem_area.mpr t,Along.refl _ _ _⟩⟩
    rintro ⟨i,a,b⟩
    by_contra d
    exact avoid ⟨_,a,_,mem_sdiff.mpr ⟨u,fun h => d (mem_area.mp h)⟩,b⟩
  have inv : Invariant (insert g H) P := by
    rintro a (rfl|t) z
    · constructor
      · rintro ⟨i,u,l⟩
        exact ⟨i,u,l.trans (Along.next _ _ _) ord⟩
      · rintro ⟨i,u,l⟩
        exact ⟨i,u,l.trans ((Along.next p _ _).symm ord) ord⟩
    by_cases w : z ∈ used H
    · have h := Linked.step t z
      rw [old w,old (area_used w (mem_area.mpr h))]
      exact ⟨fun l => l.trans h,fun l => l.trans h.symm⟩
    · have e : a z = z := Classical.byContradiction fun ne => w (mem_used.mpr ⟨_,t,ne⟩)
      rw [e]
  apply (old v).mp
  exact (r P inv).mp ⟨_,self_area _ _,Along.refl _ _ _⟩

theorem Family.join_down (h : Family p m C) (i : g ∈ C)
    (s : Sparse p H g) (avoid : ¬ Joins p H x g) (usedx : x ∈ used H)
    {a : Perm Q} (b : a ∈ C) (j : Joins p (insert g H) x a) :
    ∃ f ∈ C, Joins p H x f := by
  obtain ⟨r,l,z,d,v⟩ := j
  obtain ⟨w,n⟩ := mem_sdiff.mp d
  have old := used_mono (Set.subset_insert g H) usedx
  obtain ⟨k,cr,cz⟩ := s.both (h.order _ i) h.odd (area_used old l) w
  have a1 : Linked (insert g H) r (rot g k r) := Linked.pow (Set.mem_insert _ _) _ _
  have a2 : Linked (insert g H) z (rot g k z) := Linked.pow (Set.mem_insert _ _) _ _
  have a3 := insert_old (h.order _ i) avoid cr ((mem_area.mp l).trans a1)
  refine ⟨_,h.power i k b,_,mem_area.mpr a3,_,mem_sdiff.mpr ⟨cz,?_⟩,v.conj (rot g k)⟩
  exact fun m => n (mem_area.mpr (((mem_area.mp m).insert _).trans a2.symm))

theorem Family.join (h : Family p m C) (sub : H ⊆ C)
    (u : x ∈ used H) (v : y ∈ used H) (l : Linked C x y) (n : ¬ Linked H x y) :
    ∃ a ∈ C, Joins p H x a := by
  by_contra! e
  let P (K : Set (Perm Q)) := K ⊆ C ∧ x ∈ used K ∧ y ∈ used K ∧ ¬ Linked K x y ∧
    ∀ a ∈ C, ¬ Joins p K x a
  obtain ⟨K,⟨kc,ux,uy,r,b⟩,minimal⟩ := least_cost P
    (fun K => Fintype.card Q - (area K x).card) ⟨H,sub,u,v,n,e⟩
  obtain ⟨g,i,t,s⟩ := h.thin_escape kc ux l r b
  have kd : K ⊆ insert g K := Set.subset_insert _ _
  have ok : P (insert g K) := by
    refine ⟨Set.insert_subset i kc,used_mono kd ux,used_mono kd uy,
      fun a => r (insert_old (h.order _ i) (b _ i) uy a),?_⟩
    intro a ia j
    obtain ⟨f,m,z⟩ := h.join_down i s (b _ i) ux ia j
    exact b f m z
  have fg : (area K x).card < (area (insert g K) x).card := by
    obtain ⟨i,hi,j,hj,d⟩ := t
    apply card_lt_card
    refine ⟨area_mono kd _,fun w => hj (w (mem_area.mpr ?_))⟩
    exact ((mem_area.mp hi).insert _).trans (d.linked (Set.mem_insert _ _))
  have a := minimal _ ok
  have b := card_le_univ (area (insert g K) x)
  omega

end Jordan

end
end WSA
