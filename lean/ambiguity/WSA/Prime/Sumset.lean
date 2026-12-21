import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic.Abel

/-! An elementary bound for two colors separated by holes on a prime cycle. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Jordan

open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]

theorem steps (k : ZMod p) (e : k ≠ 0) (x y : ZMod p) : ∃ n : ℕ, x + n*k = y := by
  refine ⟨((y-x)/k).val,?_⟩
  rw [ZMod.natCast_zmod_val,div_mul_cancel₀ _ e]
  abel

theorem leaves {S : Finset (ZMod p)} (k : ZMod p) (e : k ≠ 0)
    (a : S.Nonempty) {z : ZMod p} (b : z ∉ S) : ∃ c ∈ S, c+k ∉ S := by
  by_contra! h
  obtain ⟨x,g⟩ := a
  obtain ⟨n,rfl⟩ := steps k e x z
  apply b
  clear b
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact h _ ih

theorem avoidance (S T : Finset (ZMod p)) (a : S.Nonempty) (b : T.Nonempty)
    (miss : (0 : ZMod p) ∉ S + T) : S.card + T.card ≤ (S + T).card + 1 := by
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    obtain ⟨x,rfl⟩|⟨x,hx,y,hy,ne⟩ := a.exists_eq_singleton_or_nontrivial
    · simp [Nat.add_comm]
    have m : -x ∉ T := fun h => miss (mem_add.mpr ⟨_,hx,_,h,add_neg_cancel _⟩)
    obtain ⟨c,hc,g⟩ := leaves (y-x) (sub_ne_zero.mpr ne.symm) b m
    let l := c-x
    let U := T.image (· - l)
    let R := S ∩ U
    let V := (S ∪ U).image (· + l)
    have mem (z : ZMod p) : z ∈ U ↔ z + l ∈ T := by
      exact ⟨fun h => by
        obtain ⟨t,tin,rfl⟩ := mem_image.mp h
        rwa [sub_add_cancel],
        fun h => mem_image.mpr ⟨_,h,add_sub_cancel_right _ _⟩⟩
    have xr : x ∈ R := mem_inter.mpr ⟨hx,(mem x).mpr (by
      rw [show x+l=c by unfold l; abel]; exact hc)⟩
    have sm : R ⊂ S := by
      refine ⟨inter_subset_left,fun h => g ?_⟩
      rw [show c+(y-x)=y+l by unfold l; abel]
      exact (mem y).mp (mem_inter.mp (h hy)).2
    have sub : R+V ⊆ S+T := by
      intro z hz
      obtain ⟨i,hi,j,hj,rfl⟩ := mem_add.mp hz
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
      obtain ⟨k,w⟩ := mem_inter.mp hi
      apply mem_add.mpr
      rcases mem_union.mp hd with d|d
      · exact ⟨_,d,_,(mem i).mp w,by abel⟩
      · exact ⟨_,k,_,(mem _).mp d,rfl⟩
    have v : V.Nonempty := ⟨_,mem_image.mpr ⟨x,mem_union_left _ hx,rfl⟩⟩
    have u := ih R sm V ⟨_,xr⟩ v (fun h => miss (sub h))
    have co : R.card + V.card = S.card + T.card := by
      rw [show V.card = (S ∪ U).card from
        card_image_of_injective _ (fun _ _ h => add_right_cancel h),
        Nat.add_comm,show R = S ∩ U from rfl,card_union_add_card_inter]
      congr 1
      exact card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
    exact co ▸ u.trans (Nat.add_le_add_right (card_le_card sub) 1)

theorem avoid_sub (S T : Finset (ZMod p)) (a : S.Nonempty) (b : T.Nonempty)
    (miss : Disjoint S T) : S.card + T.card ≤ (S - T).card + 1 := by
  have v := avoidance S (-T) a b.neg (by
    intro h
    obtain ⟨x,hx,y,hy,eq⟩ := mem_add.mp h
    have e : x = -y := eq_neg_of_add_eq_zero_left eq
    obtain ⟨z,hz,rfl⟩ := mem_neg.mp hy
    rw [neg_neg] at e
    exact disjoint_left.mp miss (e ▸ hx) hz)
  simpa only [card_neg,sub_eq_add_neg] using v

/-- If every shift linking two holes avoids both directions of a red-blue
crossing, there is at most one hole. Hence no nonzero shift avoids the crossing. -/
theorem one_gap {A B D : Finset (ZMod p)} (a : A.Nonempty) (b : B.Nonempty)
    (ad : Disjoint A D) (bd : Disjoint B D) (size : A.card+B.card+D.card = p)
    (avoid : ∀ i ∈ A, ∀ j ∈ B, ∀ m ∈ D, ∀ n ∈ D, i-j ≠ m-n) :
    D.card ≤ 1 := by
  by_cases d : D.Nonempty
  · have l := avoid_sub _ _ a d ad
    have r := avoid_sub _ _ b d bd
    have dis : Disjoint (A-D) (B-D) := by
      apply disjoint_left.mpr
      intro z x y
      obtain ⟨i,u,m,v,rfl⟩ := mem_sub.mp x
      obtain ⟨j,w,n,k,h⟩ := mem_sub.mp y
      exact avoid _ u _ w _ v _ k (by
        calc
          i-j = (i-m)-(j-n)+(m-n) := by abel
          _ = m-n := by rw [h,sub_self,zero_add])
    have zero {U : Finset (ZMod p)} (h : Disjoint U D) : 0 ∉ U-D := by
      intro e
      obtain ⟨x,hx,y,hy,q⟩ := mem_sub.mp e
      exact disjoint_left.mp h hx ((sub_eq_zero.mp q).symm ▸ hy)
    have v := card_le_univ (insert (0 : ZMod p) ((A-D) ∪ (B-D)))
    rw [ZMod.card,card_insert_of_not_mem (by simp [zero ad,zero bd]),
      card_union_of_disjoint dis] at v
    omega
  · simp [not_nonempty_iff_eq_empty.mp d]

theorem crosses {A B D : Finset (ZMod p)} (a : A.Nonempty) (b : B.Nonempty)
    (ab : Disjoint A B) (cover : ∀ z, z ∈ A ∨ z ∈ B ∨ z ∈ D)
    (gap : D.card ≤ 1) (k : ZMod p) (e : k ≠ 0) :
    (∃ i ∈ A, i+k ∈ B) ∨ ∃ i ∈ B, i+k ∈ A := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  obtain ⟨i,u,r⟩ := leaves k e ⟨_,hx⟩ (disjoint_right.mp ab hy)
  obtain ⟨j,w,s⟩ := leaves k e ⟨_,hy⟩ (disjoint_left.mp ab hx)
  rcases (cover _).resolve_left r with t|t
  · exact .inl ⟨_,u,t⟩
  rcases cover (j+k) with q|q
  · exact .inr ⟨_,w,q⟩
  have z := add_right_cancel (card_le_one.mp gap _ t _ (q.resolve_left s))
  exact False.elim (disjoint_left.mp ab u (z.symm ▸ w))

end Jordan

end
end WSA
