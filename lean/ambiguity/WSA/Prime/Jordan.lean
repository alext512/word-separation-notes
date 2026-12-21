import WSA.Prime.Action

/-! A proper nontrivial transitive set with fixed exterior forces double transitivity in a primitive action. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Jordan

variable {Q : Type} [Fintype Q] [DecidableEq Q] {G : Subgroup (Perm Q)}
  {W U V : Finset Q} {x y z : Q} {g : Perm Q}

structure Maximal (G : Subgroup (Perm Q)) (W U : Finset Q) : Prop where
  loc : Local G U
  inside : U ⊂ W
  large : 1 < U.card
  last : ∀ V, Local G V → V ⊂ W → V.card ≤ U.card

theorem maximal_exists (l : Local G U) (s : U ⊂ W) (u : 1 < U.card) :
    ∃ V, Maximal G W V := by
  obtain ⟨V,⟨a,b⟩,m⟩ := least_cost (fun V => Local G V ∧ V ⊂ W)
    (fun V => W.card-V.card) ⟨U,l,s⟩
  have bd := card_lt_card b
  have r := m U ⟨l,s⟩
  refine ⟨V,a,b,by omega,?_⟩
  intro X i j
  have c := m X ⟨i,j⟩
  omega

theorem Maximal.full (h : Maximal G W U) (a : Supported G W) (i : g ∈ G)
    (meet : ∃ x ∈ U, g x ∈ U) (d : ∃ x ∈ U, g x ∉ U) : U ∪ U.image g = W := by
  have sub : U ∪ U.image g ⊆ W := union_subset h.inside.1
    (image_subset_iff.mpr fun _ w => a.mem i (h.inside.1 w))
  obtain ⟨x,m,n⟩ := meet
  obtain ⟨y,u,v⟩ := d
  have loc := h.loc.union (h.loc.image i) _ n (mem_image_of_mem _ m)
  apply Subset.antisymm sub
  intro z r
  by_contra e
  have lt : U ⊂ U ∪ U.image g :=
    ⟨subset_union_left,fun t => v (t (mem_union_right _ (mem_image_of_mem _ u)))⟩
  exact not_lt.mpr (h.last _ loc ⟨sub,fun t => e (t r)⟩) (card_lt_card lt)

theorem Maximal.majority (h : Maximal G W U) (a : Primitive G W) : W.card < U.card+U.card := by
  have n : ¬ Piece G U :=
    fun m => h.inside.2 (by rw [a.pieces U h.inside.1 m h.large])
  unfold Piece at n
  push_neg at n
  obtain ⟨g,i,x,u,v,y,r,s⟩ := n
  have eq := card_union_add_card_inter U (U.image g)
  have pos := card_pos.mpr (show (U ∩ U.image g).Nonempty from
    ⟨g x,mem_inter.mpr ⟨v,mem_image_of_mem _ u⟩⟩)
  rw [h.full a.onSet i ⟨_,u,v⟩ ⟨_,r,s⟩,card_image_of_injective _ g.injective] at eq
  omega

theorem Maximal.mate (h : Maximal G W U) (a : Primitive G W) :
    Piece G (W \ U) := by
  intro g i x u v y w
  have sub : U ∪ U.image g ⊆ W := union_subset h.inside.1
    (image_subset_iff.mpr fun _ t => a.onSet.mem i (h.inside.1 t))
  have meet : ∃ z ∈ U, g z ∈ U := by
    by_contra! e
    have d : Disjoint U (U.image g) := by
      apply disjoint_left.mpr
      intro q m n
      obtain ⟨z,l,rfl⟩ := mem_image.mp n
      exact e _ l m
    have b := card_le_card sub
    rw [card_union_of_disjoint d,card_image_of_injective _ g.injective] at b
    exact not_lt.mpr b (h.majority a)
  have close (z) (l : z ∈ U) : g z ∈ U := by
    by_contra e
    obtain ⟨f,n⟩ := mem_sdiff.mp v
    rw [← h.full a.onSet i meet ⟨_,l,e⟩] at f
    have b := (mem_union.mp f).resolve_left n
    exact (mem_sdiff.mp u).2 (by simpa using b)
  refine mem_sdiff.mpr ⟨a.onSet.mem i (mem_sdiff.mp w).1,?_⟩
  have eq : U.image g = U := eq_of_subset_of_card_le
    (image_subset_iff.mpr close) (card_image_of_injective _ g.injective).ge
  intro d
  have r : g y ∈ U.image g := eq.symm ▸ d
  exact (mem_sdiff.mp w).2 (by simpa using r)

theorem Maximal.only (h : Maximal G W U) (a : Primitive G W) :
    ∃ x ∈ W, U = W.erase x := by
  obtain ⟨x,r,d⟩ := (ssubset_iff_of_subset h.inside.1).mp h.inside
  have small : (W \ U).card ≤ 1 := by
    by_contra! e
    have eq := a.pieces _ sdiff_subset (h.mate a) e
    obtain ⟨y,b⟩ := card_pos.mp (lt_trans (by decide : 0 < 1) h.large)
    have c := h.inside.1 b
    have v : y ∈ W \ U := eq.symm ▸ c
    exact (mem_sdiff.mp v).2 b
  refine ⟨x,r,?_⟩
  ext y
  refine ⟨fun b => mem_erase.mpr ⟨fun e => d (e ▸ b),h.inside.1 b⟩,fun b => ?_⟩
  obtain ⟨n,w⟩ := mem_erase.mp b
  by_contra k
  exact n (card_le_one.mp small _ (mem_sdiff.mpr ⟨w,k⟩) _ (mem_sdiff.mpr ⟨r,d⟩))

theorem Primitive.double (a : Primitive G W) (l : Local G U) (s : U ⊂ W)
    (u : 1 < U.card) : Double G W := by
  obtain ⟨V,h⟩ := maximal_exists l s u
  obtain ⟨x,r,e⟩ := h.only a
  intro y w
  obtain ⟨g,i,f⟩ := a.trans _ r _ w
  have ve : V.image g = W.erase y := by
    rw [e]
    ext z
    constructor
    · intro t
      obtain ⟨q,m,rfl⟩ := mem_image.mp t
      obtain ⟨n,b⟩ := mem_erase.mp m
      exact mem_erase.mpr ⟨fun d => n (g.injective (d.trans f.symm)),a.onSet.mem i b⟩
    · intro t
      obtain ⟨n,b⟩ := mem_erase.mp t
      refine mem_image.mpr ⟨g⁻¹ z,mem_erase.mpr ⟨?_,a.onSet.mem (G.inv_mem i) b⟩,by simp⟩
      exact fun q => n ((Perm.inv_eq_iff_eq.mp q).trans f)
  have yloc := h.loc.image i
  rw [ve] at yloc
  intro j jv k kv
  obtain ⟨f,b,d,g⟩ := yloc _ jv _ kv
  refine ⟨f,⟨b,?_⟩,g⟩
  exact Classical.byContradiction fun n => (mem_erase.mp (d (Perm.mem_support.mpr n))).1 rfl

end Jordan

end
end WSA
