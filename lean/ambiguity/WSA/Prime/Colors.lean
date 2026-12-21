import WSA.Prime.Rotation

/-! Two colors in one prime cycle force a crossing across some repeated displacement. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Jordan

variable {p m : ℕ} [Fact p.Prime] {Q : Type} [Fintype Q] [DecidableEq Q]
  {g : Perm Q} {A S D : Finset Q} {x y : Q}

def Overlap (g : Perm Q) (S : Finset Q) (j : ZMod p) : Prop :=
  ∃ x ∈ S, rot g j x ∈ S

omit [Fintype Q] [DecidableEq Q] in
theorem Overlap.neg (ord : g^p = 1) {j : ZMod p} (h : Overlap g S j) :
    Overlap g S (-j) := by
  obtain ⟨x,a,b⟩ := h
  exact ⟨_,b,by rw [rot_inv ord]; simpa⟩

omit [Fintype Q] in
theorem color_count {A B D : Finset (ZMod p)}
    (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D)
    (cover : ∀ i, i ∈ A ∨ i ∈ B ∨ i ∈ D) : A.card+B.card+D.card = p := by
  have h : A ∪ B ∪ D = univ := by ext i; simpa [or_assoc] using cover i
  have m := congrArg Finset.card h
  rw [card_univ,ZMod.card,card_union_of_disjoint (disjoint_union_left.mpr ⟨ad,bd⟩),
    card_union_of_disjoint ab] at m
  exact m

theorem crossing_forces_sparse (ord : g^p = 1)
    (hx : x ∈ A) (hy : y ∈ S \ A) (move : Along p g x y)
    (sub : A ⊆ S)
    (avoid : ∀ i : ZMod p, Overlap g (g.support \ S) i →
      ∀ a ∈ A, rot g i a ∉ S \ A) : ∀ i : ZMod p, i ≠ 0 → ¬ Overlap g (g.support \ S) i := by
  have mov := move.moves (fun e => (mem_sdiff.mp hy).2 (e ▸ hx))
  obtain ⟨l,rfl⟩ := move
  let f (i : ZMod p) := rot g i x
  let R := univ.filter (fun i => f i ∈ A)
  let B := univ.filter (fun i => f i ∈ S \ A)
  let U := univ.filter (fun i => f i ∈ g.support \ S)
  have mr (i) : i ∈ R ↔ f i ∈ A := by simp [R]
  have mb (i) : i ∈ B ↔ f i ∈ S \ A := by simp [B]
  have mu (i) : i ∈ U ↔ f i ∈ g.support \ S := by simp [U]
  have a : R.Nonempty := ⟨0,(mr _).mpr (by simpa [f])⟩
  have b : B.Nonempty := ⟨l,(mb _).mpr hy⟩
  have ab : Disjoint R B := disjoint_left.mpr fun i r s =>
    (mem_sdiff.mp ((mb i).mp s)).2 ((mr i).mp r)
  have ad : Disjoint R U := disjoint_left.mpr fun i r s =>
    (mem_sdiff.mp ((mu i).mp s)).2 (sub ((mr i).mp r))
  have bd : Disjoint B U := disjoint_left.mpr fun i r s =>
    (mem_sdiff.mp ((mu i).mp s)).2 (mem_sdiff.mp ((mb i).mp r)).1
  have cover (i) : i ∈ R ∨ i ∈ B ∨ i ∈ U := by
    rw [mr,mb,mu,mem_sdiff,mem_sdiff]
    by_cases h : f i ∈ A
    · exact .inl h
    by_cases v : f i ∈ S
    · exact .inr (.inl ⟨v,h⟩)
    exact .inr (.inr ⟨(rot_support _ _ _).mpr (Perm.mem_support.mpr mov),v⟩)
  have gap : U.card ≤ 1 := by
    refine one_gap a b ad bd (color_count ab ad bd cover) ?_
    intro i hi j hj z hz w hw e
    have ov : Overlap g (g.support \ S) (z-w) :=
      ⟨_,(mu _).mp hw,by rw [show rot g (z-w) (f w) = f z from rot_sub ord z w x]; exact (mu _).mp hz⟩
    rw [← e] at ov
    apply avoid _ (ov.neg ord) _ ((mr _).mp hi)
    rw [neg_sub,show rot g (j-i) (f i) = f j from rot_sub ord j i x]
    exact (mb _).mp hj
  intro i ne ov
  have step (j) : f (j+i) = rot g i (f j) := by
    rw [add_comm,show f (i+j) = rot g (i+j) x from rfl,rot_add ord]
    rfl
  rcases crosses a b ab cover gap i ne with ⟨j,r,s⟩|⟨j,r,s⟩
  · exact avoid i ov _ ((mr _).mp r) ((step j) ▸ ((mb _).mp s))
  · apply avoid (-i) (ov.neg ord) _ ((mr _).mp s)
    rw [step,rot_inv ord,Perm.inv_apply_self]
    exact (mb _).mp r

omit [Fintype Q] in
theorem no_overlap (ord : g^p = 1) {j : ZMod p} (h : ¬ Overlap g A j)
    (x : Q) : 2 * (univ.filter fun i : ZMod p => rot g i x ∈ A).card ≤ p := by
  let R := univ.filter fun i : ZMod p => rot g i x ∈ A
  have mem (i) : i ∈ R ↔ rot g i x ∈ A := by simp [R]
  have u : Disjoint R (R.image (j+·)) := by
    apply disjoint_left.mpr
    intro l b a
    obtain ⟨i,m,rfl⟩ := mem_image.mp a
    exact h ⟨_,(mem i).mp m,by rw [← Perm.mul_apply,← rot_add ord]; exact (mem _).mp b⟩
  have r := card_le_univ (R ∪ R.image (j+·))
  rw [card_union_of_disjoint u,card_image_of_injective _ (fun _ _ h => add_left_cancel h),
    ZMod.card] at r
  rwa [two_mul]

theorem paired_shift (ord : g^p = 1) (bound : g.support.card ≤ m*p) (odd : 2 < p)
    (big : m < A.card) (many : ∃ i : ZMod p, i ≠ 0 ∧ Overlap g D i)
    (cover : ∀ i : ZMod p, rot g i x ∈ A ∨ rot g i x ∈ D) :
    ∃ i : ZMod p, i ≠ 0 ∧ Overlap g A i ∧ Overlap g D i := by
  have pair (U : Finset Q) (h : m < U.card) : ∃ i : ZMod p, i ≠ 0 ∧ Overlap g U i := by
    by_contra! e
    exact not_le.mpr h (spaced ord bound (fun j r z a b => e j r ⟨z,a,b⟩))
  by_contra! bad
  obtain ⟨i,hi,ai⟩ := pair A big
  obtain ⟨j,hj,dj⟩ := many
  have a := no_overlap (A := A) ord (j := j) (fun u => bad _ hj u dj) x
  have d := no_overlap ord (bad _ hi ai) x
  let R := univ.filter fun r : ZMod p => rot g r x ∈ A
  let U := univ.filter fun r : ZMod p => rot g r x ∈ D
  have h : R ∪ U = univ := by ext r; simpa [R,U] using cover r
  have b := card_union_le R U
  rw [h,card_univ,ZMod.card] at b
  change 2*R.card ≤ p at a
  change 2*U.card ≤ p at d
  have po := (Fact.out : p.Prime).odd_of_ne_two odd.ne'
  obtain ⟨n,h⟩ := po
  omega

end Jordan

end
end WSA
