import WSA.Prime.Descent
import WSA.Prime.Shrink

/-! A four-point transitive group with sufficient margin has an element moving at most three points. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Jordan

variable {Q : Type} [Fintype Q] [DecidableEq Q] {g f k : Perm Q} {A B W : Finset Q}
  {G : Subgroup (Perm Q)} {x y : Q}

theorem sliced (r : g x = y) (a : x ∈ f.support) (b : y ∉ f.support)
    (u : A = (g.support.erase x).erase y) (v : B = f.support.erase x)
    (s : k x = x) (t : k y = y)
    (cost : 3 * (1+(A ∩ B.image k).card) < g.support.card +
      internal g (A ∩ B.image k) + internal f (B ∩ A.image (k⁻¹ : Perm Q))) :
    comm g (k*f*k⁻¹) ≠ 1 ∧ (comm g (k*f*k⁻¹)).support.card < g.support.card := by
  let h := k*f*k⁻¹
  let I := g.support ∩ h.support
  have H : h.support = f.support.image k := conj_supp k f
  have xh : x ∈ h.support := H.symm ▸ s ▸ mem_image_of_mem k a
  have yh : y ∉ h.support := by
    rw [H,in_image,show k⁻¹ y = y by rw [Perm.inv_eq_iff_eq,t]]
    exact b
  refine ⟨fun e => yh (r ▸ comm_closed e xh),?_⟩
  have P : A ∩ B.image k ⊆ I := by
    rw [u,v]
    exact inter_subset_inter ((erase_subset _ _).trans (erase_subset _ _))
      (H.symm ▸ image_mono k (erase_subset _ _))
  have J : (B ∩ A.image (k⁻¹ : Perm Q)).image k ⊆ I := by
    intro z l
    obtain ⟨w,m,rfl⟩ := mem_image.mp l
    obtain ⟨j,o⟩ := mem_inter.mp m
    rw [in_image,inv_inv] at o
    exact P (mem_inter.mpr ⟨o,mem_image_of_mem _ j⟩)
  have V : I ⊆ insert x (A ∩ B.image k) := by
    intro z l
    by_cases q : z = x
    · exact mem_insert.mpr (Or.inl q)
    obtain ⟨c,d⟩ := mem_inter.mp l
    have d' : z ≠ y := fun e => yh (e ▸ d)
    rw [H,in_image] at d
    rw [u,v]
    exact mem_insert.mpr (Or.inr (mem_inter.mpr
      ⟨mem_erase.mpr ⟨d',mem_erase.mpr ⟨q,c⟩⟩,in_image.mpr
        (mem_erase.mpr ⟨fun e => q ((Perm.inv_eq_iff_eq.mp e).trans s),d⟩)⟩))
  have L := internal_mono g P
  have R := internal_mono (k*f*k⁻¹) J
  rw [internal_image] at R
  have C := (card_le_card V).trans (card_insert_le _ _)
  have D := comm_bound g (k*f*k⁻¹) (show I = _ from rfl)
  omega

theorem Multi.smaller (h : Multi G W 4) (hw : Supported G W) (i : g ∈ G)
    (large : 4 ≤ g.support.card) (room : 2*g.support.card+100 ≤ W.card) :
    ∃ a ∈ G, a ≠ 1 ∧ a.support.card < g.support.card := by
  have d := hw _ i
  obtain ⟨x,a⟩ := card_pos.mp (show 0 < g.support.card by omega)
  let y := g x
  have n : y ≠ x := Perm.mem_support.mp a
  have u : y ∈ g.support := Perm.apply_mem_support.mpr a
  have xi := d a
  have yi := d u
  have e := rest_card d
  obtain ⟨z,l⟩ := card_pos.mp (show 0 < (resting W g).card by omega)
  obtain ⟨r,t⟩ := mem_sdiff.mp l
  obtain ⟨w,q,c⟩ := h.tr.send_pair hw h.two xi (mem_erase.mpr ⟨fun (b : z = x) => t (b.symm ▸ a),r⟩)
    xi (mem_erase.mpr ⟨n,yi⟩)
  let f := w.val*g*w.val⁻¹
  have fi : f ∈ G := G.mul_mem (G.mul_mem w.property i) (G.inv_mem w.property)
  have xf : x ∈ f.support := by
    unfold f
    rw [conj_supp,in_image,show w.val⁻¹ x = x by rw [Perm.inv_eq_iff_eq,q]]
    exact a
  have yf : y ∉ f.support := by
    unfold f
    rw [conj_supp,in_image,show w.val⁻¹ y = z by rw [Perm.inv_eq_iff_eq,c]]
    exact t
  let A := (g.support.erase x).erase y
  let B := f.support.erase x
  let D := (W.erase x).erase y
  have U : A ⊆ D := erase_subset_erase _ (erase_subset_erase _ d)
  have V : B ⊆ D := by
    intro j v
    exact mem_erase.mpr ⟨fun o => yf (o ▸ (mem_erase.mp v).2),erase_subset_erase _ (hw _ fi) v⟩
  have M := h.2 x xi |>.2 y (mem_erase.mpr ⟨n,yi⟩)
  have N := (hw.stop x).stop y
  have S : f.support.card = g.support.card := Perm.card_support_conj
  have L : A.card+2 = g.support.card := by
    unfold A
    rw [card_erase_of_mem (mem_erase.mpr ⟨n,u⟩),card_erase_of_mem a]
    omega
  have R : B.card+1 = g.support.card := by
    unfold B
    rw [card_erase_of_mem xf]
    omega
  have T : 2*g.support.card + 98 ≤ D.card := by
    unfold D
    rw [card_erase_of_mem (mem_erase.mpr ⟨n,yi⟩),card_erase_of_mem xi]
    omega
  obtain ⟨k,cost⟩ := M.tr.descent N M.two U V ((erase_subset _ _).trans (erase_subset _ _))
    (erase_subset _ _) (g := g) (f := f) rfl S L R large T
  have ki : k.val ∈ G := k.property.1.1
  exact ⟨_,comm_mem i (G.mul_mem (G.mul_mem ki fi) (G.inv_mem ki)),
    sliced (show g x = y from rfl) xf yf rfl rfl k.property.1.2 k.property.2 cost⟩

theorem Multi.least (h : Multi G W 4) (hw : Supported G W) (i : g ∈ G)
    (mv : g ≠ 1) (room : 2*g.support.card+100 ≤ W.card) :
    ∃ a ∈ G, a ≠ 1 ∧ a.support.card ≤ 3 := by
  obtain ⟨a,⟨j,v⟩,m⟩ := least_cost (fun a : Perm Q => a ∈ G ∧ a ≠ 1)
    (fun a => a.support.card) ⟨g,i,mv⟩
  refine ⟨a,j,v,?_⟩
  by_contra! e
  have s := m g ⟨i,mv⟩
  obtain ⟨x,u,t,b⟩ := h.smaller hw j e (by omega)
  exact not_lt.mpr (m x ⟨u,t⟩) b

end Jordan

end
end WSA
