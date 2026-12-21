import WSA.Prime.Blocks
import Mathlib.Tactic.Ring

/-! Count the support of a commutator using the two internal edge counts of the common support. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Jordan

variable {Q : Type} [DecidableEq Q] {g h k : Perm Q} {I J : Finset Q} {x : Q}

def internal (g : Perm Q) (I : Finset Q) : ℕ := (I.filter fun x => g x ∈ I).card

theorem internal_sum (g : Perm Q) (I : Finset Q) :
    internal g I = ∑ x ∈ I, mark I (g x) := by
  simp only [mark,← sum_filter,sum_const_nat (m := 1) (fun _ _ => rfl),mul_one,internal]

theorem in_image : x ∈ I.image g ↔ g⁻¹ x ∈ I := by
  constructor
  · intro l
    obtain ⟨y,a,rfl⟩ := mem_image.mp l
    simpa
  · exact fun a => mem_image.mpr ⟨_,a,g.apply_symm_apply x⟩

theorem image_mem : g x ∈ I.image g ↔ x ∈ I := by simp

theorem internal_pre (g : Perm Q) (I : Finset Q) :
    internal g I = (I ∩ I.image (g⁻¹ : Perm Q)).card := by
  unfold internal
  congr 1
  ext x
  simp only [mem_filter,mem_inter,in_image,inv_inv]

theorem internal_image (g k : Perm Q) (I : Finset Q) :
    internal (k*g*k⁻¹) (I.image k) = internal g I := by
  rw [internal_sum,internal_sum,sum_image (fun _ _ _ _ e => k.injective e)]
  simp [mark]

theorem internal_mono (g : Perm Q) (s : I ⊆ J) : internal g I ≤ internal g J := by
  apply card_le_card
  intro x a
  exact mem_filter.mpr ⟨s (mem_filter.mp a).1,s (mem_filter.mp a).2⟩

theorem internal_card (g : Perm Q) (I : Finset Q) : internal g I ≤ I.card :=
  card_le_card (filter_subset _ _)

variable [Fintype Q] {G : Subgroup (Perm Q)}

theorem conj_supp (k g : Perm Q) : (k*g*k⁻¹).support = g.support.image k := by
  rw [Perm.support_conj,map_eq_image]
  rfl

def comm (g h : Perm Q) : Perm Q := (h*g)⁻¹*(g*h)

omit [Fintype Q] [DecidableEq Q] in
theorem comm_mem (i : g ∈ G) (j : h ∈ G) : comm g h ∈ G :=
  G.mul_mem (G.inv_mem (G.mul_mem j i)) (G.mul_mem i j)

omit [Fintype Q] [DecidableEq Q] in
theorem comm_one : comm g h = 1 ↔ g*h = h*g := by
  rw [comm,inv_mul_eq_one,eq_comm]

theorem comm_closed (e : comm g h = 1) (a : x ∈ h.support) : g x ∈ h.support := by
  apply Perm.mem_support.mpr
  rw [← Perm.mul_apply,← comm_one.mp e,Perm.mul_apply]
  exact g.injective.ne (Perm.mem_support.mp a)

theorem comm_cover (g h : Perm Q) (r : I = g.support ∩ h.support) :
    (comm g h).support ⊆ I ∪ I.image (g⁻¹ : Perm Q) ∪ I.image (h⁻¹ : Perm Q) := by
  intro x a
  have n : g (h x) ≠ h (g x) :=
    fun d => Perm.mem_support.mp a (by
      change (h*g)⁻¹ ((g*h) x) = x
      rw [Perm.inv_eq_iff_eq]
      exact d)
  by_cases u : g x = x
  · by_cases v : h x = x
    · exact (n (by rw [u,v,u])).elim
    · refine mem_union_right _ (in_image.mpr ?_)
      rw [inv_inv,r]
      rw [u] at n
      exact mem_inter.mpr ⟨Perm.mem_support.mpr n,Perm.apply_mem_support.mpr (Perm.mem_support.mpr v)⟩
  · by_cases v : h x = x
    · refine mem_union_left _ (mem_union_right _ (in_image.mpr ?_))
      rw [inv_inv,r]
      rw [v] at n
      exact mem_inter.mpr ⟨Perm.apply_mem_support.mpr (Perm.mem_support.mpr u),Perm.mem_support.mpr n.symm⟩
    · rw [r]
      exact mem_union_left _ (mem_union_left _
        (mem_inter.mpr ⟨Perm.mem_support.mpr u,Perm.mem_support.mpr v⟩))

theorem comm_bound (g h : Perm Q) (r : I = g.support ∩ h.support) :
    (comm g h).support.card + internal g I + internal h I ≤ 3 * I.card := by
  have U := card_le_card (comm_cover g h r)
  have L := card_union_add_card_inter I (I.image (g⁻¹ : Perm Q))
  have R := card_union_add_card_inter (I ∪ I.image (g⁻¹ : Perm Q)) (I.image (h⁻¹ : Perm Q))
  have d := card_le_card (inter_subset_inter (subset_union_left : I ⊆ I ∪ I.image (g⁻¹ : Perm Q))
    (Subset.refl (I.image (h⁻¹ : Perm Q))))
  rw [internal_pre,internal_pre]
  rw [card_image_of_injective _ (g⁻¹).injective] at L
  rw [card_image_of_injective _ (h⁻¹).injective] at R
  omega

end Jordan

end
end WSA
