import WSA.Prime.Enlarge

/-! Permutation groups restricted to a finite set and their point stabilizers. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Jordan

variable {Q : Type} [Fintype Q] [DecidableEq Q] {G : Subgroup (Perm Q)}
  {W U V : Finset Q} {x y z : Q} {g : Perm Q}

def Supported (G : Subgroup (Perm Q)) (W : Finset Q) :=
  ∀ g ∈ G, g.support ⊆ W

def Trans (G : Subgroup (Perm Q)) (W : Finset Q) :=
  ∀ x ∈ W, ∀ y ∈ W, ∃ g ∈ G, g x = y

def Piece (G : Subgroup (Perm Q)) (U : Finset Q) :=
  ∀ g ∈ G, ∀ x ∈ U, g x ∈ U → ∀ y ∈ U, g y ∈ U

structure Primitive (G : Subgroup (Perm Q)) (W : Finset Q) : Prop where
  onSet : Supported G W
  trans : Trans G W
  pieces : ∀ U ⊆ W, Piece G U → 1 < U.card → U = W

def stop (G : Subgroup (Perm Q)) (x : Q) : Subgroup (Perm Q) where
  carrier := {g | g ∈ G ∧ g x = x}
  one_mem' := ⟨G.one_mem,rfl⟩
  mul_mem' := by
    rintro a b ⟨ha,r⟩ ⟨hb,s⟩
    exact ⟨G.mul_mem ha hb,by rw [Perm.mul_apply,s,r]⟩
  inv_mem' := by
    rintro a ⟨ha,r⟩
    exact ⟨G.inv_mem ha,by rw [Perm.inv_eq_iff_eq,r]⟩

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem stop_mem : g ∈ stop G x ↔ g ∈ G ∧ g x = x := Iff.rfl

def Double (G : Subgroup (Perm Q)) (W : Finset Q) :=
  ∀ x ∈ W, Trans (stop G x) (W.erase x)

def Local (G : Subgroup (Perm Q)) (U : Finset Q) :=
  ∀ x ∈ U, ∀ y ∈ U, ∃ g ∈ G, g.support ⊆ U ∧ g x = y

theorem Supported.mem (h : Supported G W) (i : g ∈ G) (a : x ∈ W) : g x ∈ W := by
  by_cases e : g x = x
  · rwa [e]
  exact h _ i (Perm.mem_support.mpr (fun f => e (g.injective f)))

theorem Supported.iff (h : Supported G W) (i : g ∈ G) : g x ∈ W ↔ x ∈ W :=
  ⟨fun a => by simpa using h.mem (G.inv_mem i) a,h.mem i⟩

theorem Supported.stop (h : Supported G W) (x : Q) : Supported (Jordan.stop G x) (W.erase x) := by
  rintro a ⟨i,t⟩ y l
  exact mem_erase.mpr ⟨fun e => Perm.mem_support.mp l (e.symm ▸ t),h _ i l⟩

theorem Local.union (h : Local G U) (t : Local G V) (x : Q) (hx : x ∈ U) (hy : x ∈ V) :
    Local G (U ∪ V) := by
  have move (y) (u : y ∈ U ∪ V) : ∃ a ∈ G, a.support ⊆ U ∪ V ∧ a x = y := by
    rcases mem_union.mp u with v|v
    · obtain ⟨a,i,s,r⟩ := h _ hx _ v
      exact ⟨a,i,s.trans subset_union_left,r⟩
    · obtain ⟨a,i,s,r⟩ := t _ hy _ v
      exact ⟨a,i,s.trans subset_union_right,r⟩
  intro i hi j hj
  obtain ⟨a,ma,sa,r⟩ := move i hi
  obtain ⟨b,mb,sb,v⟩ := move j hj
  refine ⟨b*a⁻¹,G.mul_mem mb (G.inv_mem ma),?_,by rw [← r,Perm.mul_apply,Perm.inv_apply_self,v]⟩
  intro y u
  by_contra e
  have m : a y = y := Classical.byContradiction fun z => e (sa (Perm.mem_support.mpr z))
  have n : b y = y := Classical.byContradiction fun z => e (sb (Perm.mem_support.mpr z))
  apply Perm.mem_support.mp u
  rw [Perm.mul_apply,show a⁻¹ y = y by rw [Perm.inv_eq_iff_eq,m],n]

theorem Local.image (h : Local G U) (i : g ∈ G) : Local G (U.image g) := by
  intro x a y b
  obtain ⟨r,l,rfl⟩ := mem_image.mp a
  obtain ⟨s,v,rfl⟩ := mem_image.mp b
  obtain ⟨f,k,t,e⟩ := h _ l _ v
  refine ⟨g*f*g⁻¹,G.mul_mem (G.mul_mem i k) (G.inv_mem i),?_,by simp [e]⟩
  rw [Perm.support_conj]
  intro z q
  obtain ⟨w,m,rfl⟩ := mem_map.mp q
  exact mem_image.mpr ⟨_,t m,rfl⟩

theorem Local.of_connected {H : Set (Perm Q)} (sub : H ⊆ G) (h : Connected H) :
    Local G (used H) := by
  intro x a y b
  obtain ⟨g,r,v⟩ := (h _ a _ b).witness
  refine ⟨g,(Subgroup.closure_le G).mpr sub r,?_,v⟩
  intro z m
  by_contra n
  have w : H ⊆ stop G z :=
    fun f j => ⟨sub j,Classical.byContradiction fun d => n (mem_used.mpr ⟨_,j,d⟩)⟩
  exact Perm.mem_support.mp m (stop_mem.mp ((Subgroup.closure_le (stop G z)).mpr w r)).2

end Jordan

end
end WSA
