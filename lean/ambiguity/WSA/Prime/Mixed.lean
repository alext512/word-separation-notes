import WSA.Prime.Blocks

/-! Two local counting inequalities for a block based at a given point. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Jordan

variable {Q : Type} [Fintype Q] [DecidableEq Q] {G : Subgroup (Perm Q)}
  {W B : Finset Q} {x y : Q} {g k : Perm Q}

omit [Fintype Q] in
theorem marks_image (B U : Finset Q) (k : Perm Q) :
    (∑ i ∈ B, mark U (k i)) = (B.image k ∩ U).card := by
  rw [← marks,sum_image (fun _ _ _ _ r => k.injective r)]

omit [Fintype Q] in
theorem product_cap (B U V : Finset Q) (dis : Disjoint U V) :
    4*((B ∩ U).card * (B ∩ V).card) ≤ B.card * B.card := by
  have t : Disjoint (B ∩ U) (B ∩ V) :=
    disjoint_left.mpr fun _ r s => disjoint_left.mp dis (mem_inter.mp r).2 (mem_inter.mp s).2
  have j := card_le_card (union_subset (inter_subset_left : B ∩ U ⊆ B)
    (inter_subset_left : B ∩ V ⊆ B))
  rw [card_union_of_disjoint t] at j
  apply le_trans _ (Nat.mul_le_mul j j)
  rcases le_total (B ∩ U).card (B ∩ V).card with h|h <;>
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le h <;> rw [e] <;> nlinarith

def edge (g : Perm Q) (i j : Q) : ℕ := if g i = j then 1 else 0

theorem edge_sum (s : g.support ⊆ W) :
    (∑ i ∈ W, ∑ j ∈ W.erase i, edge g i j) = g.support.card := by
  rw [← mark_count s]
  refine sum_congr rfl fun i _ => ?_
  unfold edge mark
  rw [sum_ite_eq]
  by_cases a : g i = i
  · simp [a,Perm.mem_support]
  · have t : g i ∈ W := s (Perm.mem_support.mpr (g.injective.ne a))
    simp [a,t,Perm.mem_support]

variable {p m : ℕ} [Fact p.Prime]

theorem Piece.mixed (h : Piece (stop G x) B) (i : g ∈ G) (ord : g^p = 1)
    (d : B.card < p) (e : k ∈ G) (W : Finset Q) :
    4 * (∑ y ∈ B, ∑ z ∈ B.erase y, mark (resting W g) (k y) * mark g.support (k z)) ≤
      B.card * B.card * mark g.support (k x) := by
  by_cases r : g (k x) = k x
  · have u : g ∈ stop G (k x) := ⟨i,r⟩
    have z (y) (a : y ∈ B) (w) (b : w ∈ B.erase y) :
        mark (resting W g) (k y) * mark g.support (k w) = 0 := by
      by_cases v : k y ∈ resting W g
      · have f := (h.image e).small u ord (by rwa [card_image_of_injective B k.injective])
          (mem_image_of_mem k a) (mem_resting.mp v).2
          (mem_image_of_mem k (mem_erase.mp b).2)
        simp [mark,Perm.mem_support,f]
      · simp [mark,v]
    rw [sum_eq_zero fun y a => sum_eq_zero (z y a),mul_zero]
    exact Nat.zero_le _
  · rw [show mark g.support (k x) = 1 by simp [mark,Perm.mem_support,r],mul_one,
      pair_formula B (fun y => mark (resting W g) (k y)) (fun z => mark g.support (k z)),
      marks_image,marks_image]
    · have a := product_cap (B.image k) _ _ (rest_dis W g)
      rwa [card_image_of_injective B k.injective] at a
    · intro y _
      by_cases v : k y ∈ resting W g
      · simp [mark,disjoint_left.mp (rest_dis W g) v]
      · simp [mark,v]

theorem Piece.edge (h : Piece (stop G x) B) (i : g ∈ G) (ord : g^p = 1)
    (size : g.support.card ≤ m*p) (d : m < B.card) (e : k ∈ G) (W : Finset Q) :
    (∑ y ∈ B, mark (resting W g) (k x) * mark g.support (k y)) ≤
      ∑ y ∈ B, ∑ z ∈ B.erase y, Jordan.edge g (k y) (k z) := by
  refine sum_le_sum fun y a => ?_
  by_cases r : k x ∈ resting W g
  · by_cases s : k y ∈ g.support
    · have u : g ∈ stop G (k x) := ⟨i,(mem_resting.mp r).2⟩
      have j := (h.image e).large u ord size (by rwa [card_image_of_injective B k.injective])
        _ (mem_image_of_mem k a)
      obtain ⟨z,b,q⟩ := mem_image.mp j
      have n : z ≠ y := by rintro rfl; exact Perm.mem_support.mp s q.symm
      apply le_trans _ (single_le_sum (f := fun z => Jordan.edge g (k y) (k z))
        (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨n,b⟩))
      simp [mark,Jordan.edge,r,s,q]
    · simp [mark,s]
  · simp [mark,r]

end Jordan

end
end WSA
