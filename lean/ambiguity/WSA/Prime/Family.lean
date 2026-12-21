import WSA.Prime.Rotation

/-! Orbits and occupied points for a family closed under conjugation. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Jordan

variable {p m : ℕ} {Q : Type} {H K C : Set (Perm Q)} {x y z : Q} {g a : Perm Q}

def Invariant (H : Set (Perm Q)) (P : Q → Prop) : Prop :=
  ∀ g ∈ H, ∀ x, P x ↔ P (g x)

def Linked (H : Set (Perm Q)) (x y : Q) : Prop :=
  ∀ P : Q → Prop, Invariant H P → (P x ↔ P y)

theorem Linked.refl (H : Set (Perm Q)) (x : Q) : Linked H x x := fun _ _ => Iff.rfl

theorem Linked.symm (h : Linked H x y) : Linked H y x := fun _ a => (h _ a).symm

theorem Linked.trans (h : Linked H x y) (t : Linked H y z) : Linked H x z :=
  fun _ a => (h _ a).trans (t _ a)

theorem Linked.iff (h : Linked H x y) : Linked H x z ↔ Linked H y z :=
  ⟨fun t => h.symm.trans t,fun t => h.trans t⟩

theorem Linked.mono (h : Linked H x y) (a : H ⊆ K) : Linked K x y :=
  fun P b => h P (fun g i => b g (a i))

theorem Linked.step (h : g ∈ H) (x : Q) : Linked H x (g x) := fun _ r => r _ h x

theorem Linked.pow (h : g ∈ H) (i : ℕ) (x : Q) : Linked H x ((g^i) x) := by
  induction i with
  | zero => exact refl _ _
  | succ i ih => rw [pow_succ',Perm.mul_apply]; exact ih.trans (step h _)

theorem Along.linked (t : Along p g x y) (h : g ∈ H) : Linked H x y := by
  obtain ⟨i,rfl⟩ := t
  exact Linked.pow h i.val _

theorem Linked.stable (H : Set (Perm Q)) (x : Q) : Invariant H (Linked H x) :=
  fun _ i _ => ⟨fun t => t.trans (step i _),fun t => t.trans (step i _).symm⟩

theorem Linked.lift (h : Linked H x y) (f : Q → Q)
    (a : ∀ g ∈ H, ∀ z, Linked K (f z) (f (g z))) : Linked K (f x) (f y) := by
  intro P b
  exact h (fun i => P (f i)) (fun g i z => a g i z _ b)

theorem Linked.conj (h : Linked H x y) (u : ∀ g ∈ H, a*g*a⁻¹ ∈ K) :
    Linked K (a x) (a y) := by
  refine h.lift a (fun g v z => ?_)
  simpa using Linked.step (u g v) (a z)

theorem Linked.witness (h : Linked H x y) :
    ∃ b ∈ Subgroup.closure H, b x = y := by
  let G := Subgroup.closure H
  let P (t : Q) := ∃ b ∈ G, b x = t
  have inv : Invariant H P := by
    intro g i z
    have hg : g ∈ G := Subgroup.subset_closure i
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨_,G.mul_mem hg hb,rfl⟩
    · rintro ⟨b,hb,v⟩
      exact ⟨_,G.mul_mem (G.inv_mem hg) hb,by rw [Perm.mul_apply,v,Perm.inv_apply_self]⟩
  exact (h P inv).mp ⟨_,G.one_mem,rfl⟩

variable [Fintype Q]

def area (H : Set (Perm Q)) (x : Q) : Finset Q := univ.filter (Linked H x)

def used (H : Set (Perm Q)) : Finset Q := univ.filter fun x => ∃ g ∈ H, g x ≠ x

@[simp] theorem mem_area : y ∈ area H x ↔ Linked H x y := by simp [area]
@[simp] theorem mem_used : x ∈ used H ↔ ∃ g ∈ H, g x ≠ x := by simp [used]

theorem self_area (H : Set (Perm Q)) (x : Q) : x ∈ area H x :=
  mem_area.mpr (Linked.refl _ _)

theorem area_eq (h : Linked H x y) : area H x = area H y := by
  ext i
  exact mem_area.trans (h.iff.trans mem_area.symm)

theorem area_mono (a : H ⊆ K) (x : Q) : area H x ⊆ area K x :=
  fun _ i => mem_area.mpr ((mem_area.mp i).mono a)

theorem used_mono (a : H ⊆ K) : used H ⊆ used K := by
  intro i h
  obtain ⟨g,t,m⟩ := mem_used.mp h
  exact mem_used.mpr ⟨g,a t,m⟩

theorem Linked.used_of_ne (h : Linked H x y) (e : x ≠ y) : x ∈ used H := by
  by_contra v
  have u (g : Perm Q) (t : g ∈ H) : g x = x :=
    Classical.byContradiction fun m => v (mem_used.mpr ⟨_,t,m⟩)
  have f : Invariant H (fun i => x = i) := by
    intro g i z
    exact ⟨fun h => h ▸ (u _ i).symm,fun h => g.injective ((u _ i).trans h)⟩
  exact e ((h _ f).mp rfl)

theorem area_used (u : x ∈ used H) : area H x ⊆ used H := by
  intro y i
  by_cases e : y = x
  · exact e.symm ▸ u
  exact (mem_area.mp i).symm.used_of_ne e

variable [DecidableEq Q]

theorem support_sub (i : g ∈ H) : g.support ⊆ used H :=
  fun _ h => mem_used.mpr ⟨_,i,Perm.mem_support.mp h⟩

theorem used_insert (H : Set (Perm Q)) (g : Perm Q) :
    used (insert g H) = used H ∪ g.support := by
  ext i
  simp [or_comm,Perm.mem_support]

structure Family (p m : ℕ) (C : Set (Perm Q)) : Prop where
  odd : 2 < p
  few : m < p
  order : ∀ g ∈ C, g ^ p = 1
  bound : ∀ g ∈ C, g.support.card ≤ m*p
  closed : ∀ a ∈ C, ∀ g ∈ C, a*g*a⁻¹ ∈ C

theorem Family.power (h : Family p m C) (i : g ∈ C) (j : ZMod p) (b : a ∈ C) :
    rot g j * a * (rot g j)⁻¹ ∈ C := by
  unfold rot
  generalize j.val = n
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ',mul_inv_rev]
    simpa only [mul_assoc] using h.closed g i _ ih

theorem Family.large [Fact p.Prime] (h : Family p m C) (sub : H ⊆ C)
    (u : x ∈ used H) : p ≤ (area H x).card := by
  obtain ⟨g,t,r⟩ := mem_used.mp u
  let f (i : ZMod p) : area H x := ⟨rot g i x,mem_area.mpr (Linked.pow t _ _)⟩
  have inj : Function.Injective f :=
    fun _ _ e => rot_inj (h.order _ (sub t)) r (congrArg Subtype.val e)
  simpa only [ZMod.card,Fintype.card_coe] using Fintype.card_le_of_injective f inj

def newSites (H : Set (Perm Q)) (g : Perm Q) : Finset Q := g.support \ used H

def Joins (p : ℕ) (H : Set (Perm Q)) (x : Q) (g : Perm Q) : Prop :=
  ∃ i ∈ area H x, ∃ j ∈ used H \ area H x, Along p g i j

omit [DecidableEq Q] in
def Escapes (p : ℕ) (H : Set (Perm Q)) (x : Q) (g : Perm Q) : Prop :=
  ∃ i ∈ area H x, ∃ j ∉ area H x, Along p g i j

theorem Joins.escapes (h : Joins p H x g) : Escapes p H x g := by
  obtain ⟨i,u,j,v,t⟩ := h
  exact ⟨_,u,_,(mem_sdiff.mp v).2,t⟩

omit [DecidableEq Q] in
theorem no_escape [Fact p.Prime] (ord : g^p = 1) (h : ¬ Escapes p H x g) (y : Q) :
    y ∈ area H x ↔ g y ∈ area H x :=
  ⟨fun a => Classical.byContradiction fun b => h ⟨_,a,_,b,Along.next p g _⟩,
   fun a => Classical.byContradiction fun b => h ⟨_,a,_,b,(Along.next p g _).symm ord⟩⟩

theorem cheaper (t : a ∈ H) {j : ZMod p}
    (ov : ∃ z ∈ newSites H g, rot g j z ∈ newSites H g) :
    (newSites H (rot g j * a * (rot g j)⁻¹)).card < (newSites H g).card := by
  obtain ⟨z,u,v⟩ := ov
  apply card_lt_card
  unfold newSites
  rw [Perm.support_conj]
  constructor
  · intro y n
    obtain ⟨b,r⟩ := mem_sdiff.mp n
    obtain ⟨x,hx,rfl⟩ := mem_map.mp b
    change rot g j x ∉ used H at r
    refine mem_sdiff.mpr ⟨(rot_support _ _ _).mpr (Perm.mem_support.mpr ?_),r⟩
    exact fun e => r ((rot_fixed e j).symm ▸ support_sub t hx)
  · intro e
    have d := (mem_sdiff.mp (e v)).1
    obtain ⟨x,hx,a⟩ := mem_map.mp d
    have eq := (rot g j).injective a
    exact (mem_sdiff.mp u).2 (eq ▸ support_sub t hx)

end Jordan

end
end WSA
