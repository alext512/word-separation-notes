import WSA.Variation.Profile

/-! At most one exceptional layer per moving orbit, even with repeated prime periods. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {Q : Type} [Fintype Q] {f : Equiv.Perm Q} {S : Finset Q} {i : Q}
  {F : ℕ → Space Q} {j k n t : ℕ}

def Exceptional (f : Equiv.Perm Q) (F : ℕ → Space Q) (j : ℕ) :=
  ∃ x ∈ F (j+1), (shiftOp f - 1) x ∉ F j

def toll (f : Equiv.Perm Q) (F : ℕ → Space Q) (n : ℕ) :=
  ((Finset.range n).filter (Exceptional f F)).card

def CoversDiff (f : Equiv.Perm Q) (S : Finset Q) (F : ℕ → Space Q) :=
  ∀ j, ∀ x ∈ F j, ∀ a, x (f a) ≠ x a → ∃ i ∈ S, a ∈ orbit f i

def FirstDiff (f : Equiv.Perm Q) (i : Q) (F : ℕ → Space Q) (j : ℕ) :=
  (∃ x ∈ F (j+1), difference f i x ≠ 0) ∧ ∀ x ∈ F j, difference f i x = 0

def residual (f : Equiv.Perm Q) (i : Q) (F : ℕ → Space Q) (j : ℕ) :=
  F j ⊓ LinearMap.ker (difference f i)

omit [Fintype Q] in
theorem toll_succ (f : Equiv.Perm Q) (F : ℕ → Space Q) (j : ℕ) :
    toll f F (j+1) = toll f F j + if Exceptional f F j then 1 else 0 := by
  unfold toll
  rw [Finset.range_add_one,Finset.filter_insert]
  split <;> simp

omit [Fintype Q] in
theorem toll_mono (f : Equiv.Perm Q) (F : ℕ → Space Q) : Monotone (toll f F) :=
  monotone_nat_of_le_succ (fun j => by rw [toll_succ]; exact Nat.le_add_right _ _)

omit [Fintype Q] in
theorem first_unique (m : Monotone F) (a : FirstDiff f i F j) (b : FirstDiff f i F k) :
    j = k := by
  obtain ⟨⟨x,u,v⟩,z⟩ := a
  obtain ⟨⟨y,e,w⟩,r⟩ := b
  rcases lt_trichotomy j k with l|l|l
  · exact False.elim (v (r _ (m l u)))
  · exact l
  · exact False.elim (w (z _ (m l e)))

theorem residual_cover (h : CoversDiff f (insert i S) F) :
    CoversDiff f S (residual f i F) := by
  intro j x m a ne
  obtain ⟨b,k,e⟩ := h j x (Submodule.mem_inf.mp m).1 a ne
  rcases Finset.mem_insert.mp k with rfl|u
  · have g := LinearMap.mem_ker.mp (Submodule.mem_inf.mp m).2
    exact False.elim (ne (sub_eq_zero.mp ((difference_apply x e).symm.trans (congrFun g a))))
  · exact ⟨b,u,e⟩

theorem residual_step (m : Monotone F) (inv : ∀ j, Invar (shiftOp f) (F j))
    (p : (Function.minimalPeriod f i).Prime) (h : Exceptional f F j) :
    Exceptional f (residual f i F) j ∨ FirstDiff f i F j := by
  obtain ⟨x,a,b⟩ := h
  have good (z : Col Q) (k : z ∈ F j) (w : difference f i z = difference f i x) :
      Exceptional f (residual f i F) j := by
    refine ⟨x-z,Submodule.mem_inf.mpr ⟨(F _).sub_mem a (m (Nat.le_succ j) k),
      LinearMap.mem_ker.mpr (by rw [map_sub,w,sub_self])⟩,fun v => b ?_⟩
    have r := (Submodule.mem_inf.mp v).1
    rw [map_sub] at r
    have u : (shiftOp f - 1) z ∈ F j := (F j).sub_mem (inv j _ k) k
    simpa only [sub_add_cancel] using (F j).add_mem r u
  by_cases z : difference f i x = 0
  · exact Or.inl (good 0 (F j).zero_mem (by rw [map_zero,z]))
  by_cases l : ∀ y ∈ F j, difference f i y = 0
  · exact Or.inr ⟨⟨x,a,z⟩,l⟩
  push_neg at l
  obtain ⟨y,u,v⟩ := l
  obtain ⟨w,r,b'⟩ := orbit_generator (inv j) p u v x
  exact Or.inl (good w r b')

theorem exceptional_count (m : Monotone F) (inv : ∀ j, Invar (shiftOp f) (F j))
    (p : ∀ i ∈ S, (Function.minimalPeriod f i).Prime) (cov : CoversDiff f S F) (n : ℕ) :
    toll f F n ≤ S.card := by
  induction S using Finset.induction_on generalizing F with
  | empty =>
    have h (j : ℕ) : ¬ Exceptional f F j := by
      rintro ⟨x,a,b⟩
      have fix : shiftOp f x = x := by
        funext i
        by_contra g
        obtain ⟨k,c,_⟩ := cov _ x a i g
        simp at c
      exact b (by rw [LinearMap.sub_apply,Module.End.one_apply,fix,sub_self]; exact (F j).zero_mem)
    have z : (Finset.range n).filter (Exceptional f F) = ∅ := by ext; simp [h]
    simp [toll,z]
  | @insert i S ni ih =>
    have l := ih (F := residual f i F)
      (fun a b z => inf_le_inf_right _ (m z))
      (fun j => (inv j).interKer (difference_commute _ _))
      (fun k a => p k (Finset.mem_insert_of_mem a)) (residual_cover cov)
    let A := (Finset.range n).filter (Exceptional f (residual f i F))
    let B := (Finset.range n).filter (FirstDiff f i F)
    have small : B.card ≤ 1 := Finset.card_le_one.mpr (fun _ x _ y =>
      first_unique m (Finset.mem_filter.mp x).2 (Finset.mem_filter.mp y).2)
    have sub : (Finset.range n).filter (Exceptional f F) ⊆ A ∪ B := by
      intro j a
      obtain ⟨g,b⟩ := Finset.mem_filter.mp a
      apply Finset.mem_union.mpr
      exact (residual_step m inv (p i (by simp)) b).imp
        (fun k => Finset.mem_filter.mpr ⟨g,k⟩) (fun k => Finset.mem_filter.mpr ⟨g,k⟩)
    rw [Finset.card_insert_of_not_mem ni]
    exact (Finset.card_le_card sub).trans
      ((Finset.card_union_le A B).trans (Nat.add_le_add l small))

theorem PrimeCycles.toll_le (h : PrimeCycles f t) (m : Monotone F)
    (inv : ∀ j, Invar (shiftOp f) (F j)) (n : ℕ) : toll f F n ≤ t := by
  obtain ⟨p,S,l,cov⟩ := h
  let R := S.filter fun i => f i ≠ i
  have covers : CoversDiff f R F := by
    intro j x _ a ne
    have mov : f a ≠ a := fun e => ne (congrArg x e)
    obtain ⟨i,u,v⟩ := cov a mov
    refine ⟨i,Finset.mem_filter.mpr ⟨u,fun z => ?_⟩,v⟩
    obtain ⟨k,rfl⟩ := v
    exact mov (by rw [Function.iterate_fixed z k,z])
  exact (exceptional_count m inv (fun i a => p i (Finset.mem_filter.mp a).2)
    covers n).trans ((Finset.card_filter_le _ _).trans l)

end
end WSA
