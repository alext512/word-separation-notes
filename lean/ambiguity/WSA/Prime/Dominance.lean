import WSA.Prime.Minimum

/-! A prime-order generator cannot permute a large family of disjoint large orbits. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Jordan

variable {p m : ℕ} [Fact p.Prime] {Q : Type} [Fintype Q] [DecidableEq Q]
  {C H K : Set (Perm Q)} {x y : Q} {g : Perm Q}

omit [Fintype Q] [DecidableEq Q] in
theorem preserve_powers (ord : g^p = 1) {j : ZMod p} (ne : j ≠ 0)
    (action : ∀ a b, Linked K x a → Linked K x b → Linked H a b →
      Linked H (rot g j a) (rot g j b))
    (u : g ∈ K) (i : ZMod p) {a b : Q} (r : Linked K x a) (s : Linked K x b)
    (t : Linked H a b) : Linked H (rot g i a) (rot g i b) := by
  obtain ⟨n,h⟩ := rot_sweep ord ne i
  rw [← h]
  clear h
  have stable (n : ℕ) (z : Q) : Linked K z ((rot g j ^ n) z) := by
    unfold rot
    rw [← pow_mul]
    exact Linked.pow u _ _
  induction n with
  | zero => exact t
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply,Perm.mul_apply]
    exact action _ _ (r.trans (stable _ _)) (s.trans (stable _ _)) ih

theorem Family.dominates (h : Family p m C) (i : g ∈ C)
    (u : m < (area H x).card) (sub : H ⊆ K) (b : g ∈ K)
    {j : ZMod p} (ne : j ≠ 0)
    (action : ∀ a b, Linked K x a → Linked K x b → Linked H a b →
      Linked H (rot g j a) (rot g j b))
    (l : Linked (insert g H) x y) : Linked H x y := by
  have ord := h.order _ i
  have ov : ∃ k : ZMod p, k ≠ 0 ∧ Overlap g (area H x) k := by
    by_contra! e
    exact not_le.mpr u (spaced ord (h.bound _ i) (fun j r z a b => e j r ⟨z,a,b⟩))
  obtain ⟨k,d,z,r,s⟩ := ov
  have closed (a : Q) (t : Linked H x a) : Linked H x (rot g k a) :=
    (mem_area.mp s).trans (preserve_powers ord ne action b k ((mem_area.mp r).mono sub)
      (t.mono sub) ((mem_area.mp r).symm.trans t))
  have all (v : ZMod p) (a : Q) (t : Linked H x a) : Linked H x (rot g v a) := by
    obtain ⟨n,w⟩ := rot_sweep ord d v
    rw [← w]
    clear w
    induction n with
    | zero => exact t
    | succ n ih =>
      rw [pow_succ',Perm.mul_apply]
      exact closed _ ih
  have inv : Invariant (insert g H) (Linked H x) := by
    rintro a (rfl|z) q
    · constructor
      · intro t
        simpa using all 1 _ t
      · intro t
        have v := all (-1) _ t
        rw [rot_inv ord,rot_one,Perm.inv_apply_self] at v
        exact v
    exact Linked.stable H x _ z q
  exact (l _ inv).mp (Linked.refl _ _)

theorem Family.fresh (h : Family p m C) (sub : H ⊆ C) (i : g ∈ C)
    (k : Best p C H g) (u : x ∈ used H) (join : Joins p H x g)
    (bad : ¬ Sparse p H g) : ∃ z ∈ area (insert g H) x, z ∉ used H := by
  by_contra! n
  unfold Sparse at bad
  push_neg at bad
  obtain ⟨j,r,w⟩ := bad
  obtain ⟨z,_,a,l⟩ := join.other
  apply l
  exact h.dominates i (h.few.trans_le (h.large sub u)) (Set.subset_insert _ _)
    (Set.mem_insert _ _) r (fun x y p q t => h.preserve sub i k w t
      (n _ (mem_area.mpr (p.trans (Linked.pow (Set.mem_insert _ _) _ _))))
      (n _ (mem_area.mpr (q.trans (Linked.pow (Set.mem_insert _ _) _ _))))) a

theorem Family.expensive (h : Family p m C) (sub : H ⊆ C) (i : g ∈ C)
    (k : Best p C H g) (u : x ∈ used H) (join : Joins p H x g)
    (bad : ¬ Sparse p H g) : (used H ∩ area (insert g H) x).card <
      (g.support ∩ area (insert g H) x).card := by
  obtain ⟨z,r,s⟩ := h.fresh sub i k u join bad
  have l := area_used (used_mono (Set.subset_insert _ _) u) r
  rw [used_insert] at l
  apply card_lt_card
  constructor
  · intro y t
    exact mem_inter.mpr ⟨h.all_moved sub i k u join bad t,(mem_inter.mp t).2⟩
  · intro b
    exact s (mem_inter.mp (b (mem_inter.mpr ⟨(mem_union.mp l).resolve_left s,r⟩))).1

end Jordan

end
end WSA
