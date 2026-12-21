import WSA.Prime.Least
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! Interpolate a conjugator on the support of a transposition or three-cycle. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Jordan

variable {Q : Type} [Fintype Q] [DecidableEq Q] {g f : Perm Q} {S W : Finset Q}
  {G : Subgroup (Perm Q)} {k : ℕ}

theorem Multi.interpolate (h : Multi G W k) (hw : Supported G W)
    (s : S ⊆ W) (im : ∀ i ∈ S, g i ∈ W) (small : S.card ≤ k) :
    ∃ a ∈ G, ∀ i ∈ S, a i = g i := by
  induction k generalizing G W S g with
  | zero =>
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero small)]
    exact ⟨1,G.one_mem,by simp⟩
  | succ k ih =>
    by_cases v : S.Nonempty
    · obtain ⟨x,a⟩ := v
      obtain ⟨l,r,c⟩ := h.tr _ (s a) _ (im x a)
      have I (y) (b : y ∈ S.erase x) : (l⁻¹*g) y ∈ W.erase x := by
        obtain ⟨n,d⟩ := mem_erase.mp b
        refine mem_erase.mpr ⟨fun e => n (g.injective ?_),hw.mem (g := l⁻¹) (G.inv_mem r) (im y d)⟩
        exact (Perm.inv_eq_iff_eq.mp (show l⁻¹ (g y) = x from e)).trans c
      obtain ⟨j,⟨t,z⟩,q⟩ := ih (h.2 x (s a)) (hw.stop x) (erase_subset_erase x s) I
        (by rw [card_erase_of_mem a]; omega)
      refine ⟨l*j,G.mul_mem r t,fun y b => ?_⟩
      by_cases e : y = x
      · rw [e,Perm.mul_apply,z,c]
      · rw [Perm.mul_apply,q y (mem_erase.mpr ⟨e,b⟩),Perm.mul_apply,Perm.apply_inv_self]
    · exact ⟨1,G.one_mem,by simp [not_nonempty_iff_eq_empty.mp v]⟩

theorem Multi.conjugate (h : Multi G univ k) (i : g ∈ G)
    (small : g.support.card ≤ k) (t : Perm Q) : t*g*t⁻¹ ∈ G := by
  have hw : Supported G univ := fun _ _ => subset_univ _
  obtain ⟨a,j,u⟩ := h.interpolate hw (subset_univ _) (fun _ _ => mem_univ _) small (g := t)
  have e : a*g*a⁻¹ = t*g*t⁻¹ := by
    have d : g.support.image a = g.support.image t := image_congr u
    apply Perm.support_congr
    · rw [conj_supp,conj_supp,d]
    intro x r
    rw [conj_supp] at r
    obtain ⟨y,z,rfl⟩ := mem_image.mp r
    rw [Perm.mul_apply,Perm.mul_apply,show a⁻¹ (t y) = y by rw [Perm.inv_eq_iff_eq,u _ z],
      u _ (Perm.apply_mem_support.mpr z)]
    simp
  rw [← e]
  exact G.mul_mem (G.mul_mem j i) (G.inv_mem j)

theorem Multi.alternating (h : Multi G univ 4) (i : g ∈ G) (v : g ≠ 1)
    (room : 2*g.support.card+100 ≤ Fintype.card Q) : alternatingGroup Q ≤ G := by
  rw [← card_univ] at room
  obtain ⟨a,j,t,s⟩ := h.least (fun _ _ => subset_univ _) i v room
  have n := Perm.one_lt_card_support_of_ne_one t
  by_cases e : a.support.card = 2
  · have all : (⊤ : Subgroup (Perm Q)) ≤ G := by
      rw [← Perm.closure_isSwap,Subgroup.closure_le]
      rintro f ⟨x,y,d,rfl⟩
      obtain ⟨z,w,b,rfl⟩ := Perm.card_support_eq_two.mp e
      obtain ⟨k,q⟩ := isConj_iff.mp (Perm.isConj_swap b d)
      rw [← q]
      exact h.conjugate j (by omega) _
    exact le_top.trans all
  · have c := card_support_eq_three_iff.mp (show a.support.card = 3 by omega)
    rw [← Perm.closure_three_cycles_eq_alternating,Subgroup.closure_le]
    intro f m
    have r : f.IsThreeCycle := m
    obtain ⟨k,q⟩ := isConj_iff.mp
      (Perm.isConj_iff_cycleType_eq.mpr (c.cycleType.trans r.cycleType.symm))
    rw [← q]
    exact h.conjugate j (by omega) _

/-- A sufficient large-prime criterion in a primitive natural action.
No hypothesis about classification or a list of primitive subgroups is needed. -/
theorem Primitive.alternating {p : ℕ} [Fact p.Prime] (h : Primitive G univ)
    (i : g ∈ G) (ord : g^p = 1) (v : g ≠ 1)
    (half : 2*g.support.card < Fintype.card Q)
    (large : 1000000 * (Nat.sqrt (Fintype.card Q) + 1) ≤ p) : alternatingGroup Q ≤ G := by
  obtain ⟨m,size⟩ := prime_support_dvd ord
  rw [mul_comm] at size
  have pos : 0 < m := by
    have q := Perm.one_lt_card_support_of_ne_one v
    by_contra! e
    rw [show m = 0 by omega,zero_mul] at size
    omega
  let b := Nat.sqrt (Fintype.card Q) + 1
  have q : Fintype.card Q < b^2 := Nat.lt_succ_sqrt' _
  have B : 1000000*b ≤ p := large
  have P : 0 < b := Nat.succ_pos _
  have M : m < b := by
    by_contra! d
    have r := Nat.mul_le_mul d (show b ≤ p by omega)
    rw [sq] at q
    omega
  have L : m*m + 2 < m*p := by
    have r := Nat.mul_le_mul_left m (show m+3 ≤ p by omega)
    rw [mul_add,mul_comm m 3] at r
    omega
  have u := h.four i ord v (by omega) (m := m) (by omega) size.le
    (by rwa [card_univ]) (by rw [card_univ]; omega)
  obtain ⟨a,j,t,e⟩ := u.margin h.onSet i ord v
    (by rw [card_univ]; omega) (by rwa [card_univ])
  rw [card_univ] at e
  exact u.alternating j t e

end Jordan

end
end WSA
