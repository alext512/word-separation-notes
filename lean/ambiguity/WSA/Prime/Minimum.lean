import WSA.Prime.Attach

/-! A repeated displacement of new points cannot merge old components at minimum cost. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Jordan

variable {p m : ℕ} [Fact p.Prime] {Q : Type} [Fintype Q] [DecidableEq Q]
  {C H : Set (Perm Q)} {x y : Q} {g : Perm Q}

def within (C : Set (Perm Q)) (S : Finset Q) : Set (Perm Q) :=
  {a | a ∈ C ∧ a.support ⊆ S}

omit [Fact p.Prime] in
theorem Family.within (h : Family p m C) (S : Finset Q) : Family p m (Jordan.within C S) := by
  refine ⟨h.odd,h.few,fun a i => h.order a i.1,fun a i => h.bound a i.1,?_⟩
  rintro a ⟨i,u⟩ b ⟨j,v⟩
  refine ⟨h.closed _ i _ j,?_⟩
  rw [Perm.support_conj]
  intro z l
  obtain ⟨y,e,rfl⟩ := mem_map.mp l
  change a y ∈ S
  by_cases k : a y = y
  · rw [k]; exact v e
  exact u (Perm.mem_support.mpr (fun f => k (a.injective f)))

def Best (p : ℕ) (C H : Set (Perm Q)) (g : Perm Q) : Prop :=
  ∀ a ∈ C, ∀ v ∈ used H, Joins p H v a → (newSites H g).card ≤ (newSites H a).card

theorem Family.preserve (h : Family p m C) (sub : H ⊆ C) (i : g ∈ C) (k : Best p C H g)
    {j : ZMod p} (ov : Overlap g (newSites H g) j) (l : Linked H x y)
    (u : rot g j x ∈ used H) (v : rot g j y ∈ used H) :
    Linked H (rot g j x) (rot g j y) := by
  obtain ⟨z,t,r⟩ := ov
  let f := rot g j
  let V := (used (insert g H)).erase (f z)
  have old : used H ⊆ V := fun x a => mem_erase.mpr
    ⟨fun e => (mem_sdiff.mp r).2 (e ▸ a),used_mono (Set.subset_insert _ _) a⟩
  have inside : H ⊆ Jordan.within C V := fun _ e => ⟨sub e,(support_sub e).trans old⟩
  have lifted : Linked (Jordan.within C V) (f x) (f y) := by
    apply l.conj
    intro a b
    refine ⟨h.power i j (sub b),?_⟩
    rw [Perm.support_conj]
    intro q d
    obtain ⟨w,o,rfl⟩ := mem_map.mp d
    refine mem_erase.mpr ⟨?_,rot_used j (used_mono (Set.subset_insert _ _) (support_sub b o))⟩
    exact fun e => (mem_sdiff.mp t).2 (f.injective e ▸ support_sub b o)
  by_contra n
  obtain ⟨a,⟨ca,w⟩,d⟩ := (h.within V).join inside u v lifted n
  apply not_lt.mpr (k _ ca _ u d)
  apply card_lt_card
  constructor
  · intro z b
    obtain ⟨a1,a2⟩ := mem_sdiff.mp b
    have q := (mem_erase.mp (w a1)).2
    rw [used_insert] at q
    exact mem_sdiff.mpr ⟨(mem_union.mp q).resolve_left a2,a2⟩
  · exact fun o => (mem_erase.mp (w (mem_sdiff.mp (o r)).1)).1 rfl

theorem Family.fixed_sparse (h : Family p m C) (sub : H ⊆ C) (i : g ∈ C)
    (k : Best p C H g) (u : x ∈ used H) (join : Joins p H x g)
    (fixed : g x = x) : Sparse p H g := by
  obtain ⟨a,r,b,s,v⟩ := join
  refine crossing_forces_sparse (h.order _ i) r s v (area_used u) ?_
  intro j ov y l m
  have z := h.preserve sub i k ov (mem_area.mp l) (by rwa [rot_fixed fixed])
    (mem_sdiff.mp m).1
  rw [rot_fixed fixed] at z
  exact (mem_sdiff.mp m).2 (mem_area.mpr z)

omit [Fact p.Prime] in
theorem Joins.other (a : Joins p H x g) :
    ∃ z ∈ used H, Linked (insert g H) x z ∧ ¬ Linked H x z := by
  obtain ⟨i,r,j,s,l⟩ := a
  exact ⟨_,(mem_sdiff.mp s).1,((mem_area.mp r).insert _).trans (l.linked (Set.mem_insert _ _)),
    fun h => (mem_sdiff.mp s).2 (mem_area.mpr h)⟩

theorem Joins.transport (a : Joins p H x g) (ord : g^p = 1) (u : x ∈ used H)
    (l : Linked (insert g H) x y) : Joins p H y g := by
  by_contra n
  have z := insert_old ord n u l.symm
  obtain ⟨b,w,r,f⟩ := a.other
  exact f (z.symm.trans (insert_old ord n w (l.symm.trans r)))

theorem Family.all_moved (h : Family p m C) (sub : H ⊆ C) (i : g ∈ C)
    (k : Best p C H g) (u : x ∈ used H) (join : Joins p H x g)
    (bad : ¬ Sparse p H g) : used H ∩ area (insert g H) x ⊆ g.support := by
  intro z t
  obtain ⟨a,b⟩ := mem_inter.mp t
  exact Perm.mem_support.mpr fun f => bad (h.fixed_sparse sub i k a
    (join.transport (h.order _ i) u (mem_area.mp b)) f)

end Jordan

end
end WSA
