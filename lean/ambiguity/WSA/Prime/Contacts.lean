import WSA.Prime.Commutator
import WSA.Prime.Mixed

/-! Counts of common vertices and internal edges for translates of a set. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Jordan

variable {Q : Type} [DecidableEq Q] {g h k : Perm Q} {A B W : Finset Q} {x : Q}

theorem distinct_marks (s : B ⊆ W) :
    (∑ i ∈ W, ∑ j ∈ W.erase i, mark B i * mark B j) = B.card * (B.card-1) := by
  have E (i) (a : i ∈ B) : ∑ j ∈ W.erase i, mark B j = B.card - 1 := by
    have d : W.erase i ∩ B = B.erase i := by
      ext z
      simp only [mem_inter,mem_erase]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,s h.2⟩,h.2⟩⟩
    rw [marks,d,card_erase_of_mem a]
  have F : W.filter (· ∈ B) = B :=
    Subset.antisymm (fun _ v => (mem_filter.mp v).2) (fun _ v => mem_filter.mpr ⟨s v,v⟩)
  simp_rw [← mul_sum]
  conv_lhs =>
    arg 2
    ext i
    lhs
    unfold mark
  simp only [ite_mul,one_mul,zero_mul,← sum_filter,F]
  exact sum_const_nat E

theorem internal_inter (g k : Perm Q) (A B : Finset Q) :
    internal g (A ∩ B.image (k⁻¹ : Perm Q)) =
    ∑ x ∈ A.filter (fun x => g x ∈ A), mark B (k x) * mark B (k (g x)) := by
  have S : ((A ∩ B.image (k⁻¹ : Perm Q)).filter (fun x => g x ∈ A ∩ B.image (k⁻¹ : Perm Q))) =
      ((A.filter (fun x => g x ∈ A)).filter (fun x => k x ∈ B ∧ k (g x) ∈ B)) := by
    ext x
    simp only [mem_filter,mem_inter,in_image,inv_inv]
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩
  have C (U : Finset Q) : U.card = ∑ _ ∈ U, 1 := by simp
  rw [internal,S,C,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases a : k x ∈ B <;> simp [mark,a]

variable [Fintype Q] {G : Subgroup (Perm Q)}

theorem internal_near (s : A ⊆ g.support) : 2*A.card ≤ g.support.card + internal g A := by
  have u : A.image (g⁻¹ : Perm Q) ⊆ g.support := by
    intro x h
    rw [in_image,inv_inv] at h
    exact Perm.apply_mem_support.mp (s h)
  have v := card_le_card (union_subset s u)
  have e := card_union_add_card_inter A (A.image (g⁻¹ : Perm Q))
  rw [card_image_of_injective A (g⁻¹).injective] at e
  rw [internal_pre]
  omega

theorem Trans.common (tr : Trans G W) (hw : Supported G W) (a : A ⊆ W) (b : B ⊆ W) :
    W.card * (∑ k : G, (A ∩ B.image k.val).card) = B.card * (Fintype.card G * A.card) := by
  have r (k : G) : (A ∩ B.image k.val).card = ∑ x ∈ B, mark A (k.val x) := by
    rw [marks_image,inter_comm]
  simp_rw [r]
  rw [sum_comm,mul_sum]
  exact sum_const_nat fun i hi => tr.single hw (b hi) a

theorem Trans.contacts (tr : Trans G W) (hw : Supported G W) (two : Double G W)
    (a : A ⊆ W) (b : B ⊆ W) (u : A ⊆ g.support) :
    W.card * (W.card - 1) *
        (∑ k : G, internal g (A ∩ B.image (k.val⁻¹ : Perm Q))) =
    internal g A * (Fintype.card G * (B.card * (B.card-1))) := by
  simp_rw [internal_inter]
  rw [sum_comm,mul_sum,internal]
  refine sum_const_nat fun x hx => ?_
  obtain ⟨l,r⟩ := mem_filter.mp hx
  have d : g x ∈ W.erase x := mem_erase.mpr ⟨Perm.mem_support.mp (u l),a r⟩
  have z := tr.pair_count hw two (a l) d (fun i j => mark B i * mark B j)
  rwa [distinct_marks b] at z

theorem Trans.contacts_inv (tr : Trans G W) (hw : Supported G W) (two : Double G W)
    (a : A ⊆ W) (b : B ⊆ W) (u : A ⊆ g.support) :
    W.card * (W.card - 1) * (∑ k : G, internal g (A ∩ B.image k.val)) =
    internal g A * (Fintype.card G * (B.card * (B.card-1))) := by
  rw [← tr.contacts hw two a b u]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv G) _ _ (fun k => ?_)
  change internal g _ = internal g (A ∩ B.image ((k.val⁻¹)⁻¹ : Perm Q))
  rw [inv_inv]

end Jordan

end
end WSA
