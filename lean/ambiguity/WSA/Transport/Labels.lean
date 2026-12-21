import WSA.Transport.Even

/-! Routing labels with two spare outside sites and all other outside sites remaining isolated. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Transport

variable {ι : Type} {q k x y a b : ℕ} {N : Tab ℕ} {S R : Set ℕ} {w : Word}

theorem Short.assign (hq : 11 ≤ q) {u v : ι → ℕ}
    (hu : ∀ i, DataSite q (u i)) (hv : ∀ i, DataSite q (v i))
    (iu : Function.Injective u) (iv : Function.Injective v)
    (dx : DataSite q x) (dy : DataSite q y) (ne : x ≠ y)
    (fx : ∀ i, u i ≠ x) (fy : ∀ i, u i ≠ y) (L : Finset ι) :
    ∃ f, Short q (L.card * doubleCost q) f ∧ ∀ i ∈ L, f (u i) = v i := by
  induction L using Finset.induction_on with
  | empty => exact ⟨1,.one _ _,by simp⟩
  | @insert i L hi ih =>
    obtain ⟨f,m,g⟩ := ih
    rw [Finset.card_insert_of_not_mem hi,Nat.succ_mul,add_comm]
    by_cases h : f (u i) = v i
    · refine ⟨f,m.weaken (by omega),fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|e
      · exact h
      · exact g _ e
    have z := two_swaps hq ((m.fwd.mobile.mem _).mpr (hu i)) (hv i) h
      ((m.fwd.mobile.mem _).mpr dx) ((m.fwd.mobile.mem _).mpr dy) (f.injective.ne ne)
    refine ⟨_,z.mul m,fun j hj => ?_⟩
    rw [Perm.mul_apply,Perm.mul_apply,swap_apply_of_ne_of_ne
      (f.injective.ne (fx j)) (f.injective.ne (fy j))]
    rcases Finset.mem_insert.mp hj with rfl|e
    · exact swap_apply_left _ _
    have n : j ≠ i := fun t => hi (t ▸ e)
    have r : f (u j) ≠ v i := by rw [g j e]; exact iv.ne n
    rw [swap_apply_of_ne_of_ne (f.injective.ne (iu.ne n)) r,g j e]

theorem Short.matching [Fintype ι] (hq : 11 ≤ q) (size : Fintype.card ι + 8 ≤ q)
    {u v : ι → ℕ} (hu : ∀ i, DataSite q (u i)) (hv : ∀ i, DataSite q (v i))
    (iu : Function.Injective u) (iv : Function.Injective v) :
    ∃ f, Short q (outsideCost q) f ∧ ∀ i, f (u i) = v i := by
  let L := Finset.univ.image u
  have t : 1 < (Finset.Ico 6 q \ L).card := by
    have h := Finset.card_le_card_sdiff_add_card (s := Finset.Ico 6 q) (t := L)
    have l : L.card ≤ Fintype.card ι := Finset.card_image_le
    rw [Nat.card_Ico] at h
    omega
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp t
  simp only [Finset.mem_sdiff,Finset.mem_Ico,L,Finset.mem_image,Finset.mem_univ,true_and,
    not_exists] at hx hy
  obtain ⟨f,m,g⟩ := Short.assign hq hu hv iu iv hx.1 hy.1 ne hx.2 hy.2 Finset.univ
  rw [Finset.card_univ] at m
  exact ⟨f,m.weaken (Nat.mul_le_mul_right _ (by omega)),fun i => g i (Finset.mem_univ i)⟩


structure Isolated (N : Tab ℕ) (w : Word) (a b : ℕ) : Prop where
  forward : ∀ i, Away a i → ∃ j, Away b j ∧ Rigid N w i j
  backward : ∀ j, Away b j → ∃ i, Away a i ∧ Rigid N w i j

theorem Isolated.rev (h : Isolated N w a b) : Isolated (revTab N) w.reverse b a := by
  constructor
  · intro j hj
    obtain ⟨i,hi,t⟩ := h.backward j hj
    exact ⟨i,hi,t.rev⟩
  · intro i hi
    obtain ⟨j,hj,t⟩ := h.forward i hi
    exact ⟨j,hj,t.rev⟩

theorem Isolated.cat {c : ℕ} {v : Word} (h : Isolated N w a b) (g : Isolated N v b c) :
    Isolated N (w++v) a c := by
  constructor
  · intro i hi
    obtain ⟨j,hj,t⟩ := h.forward i hi
    obtain ⟨l,hl,r⟩ := g.forward j hj
    exact ⟨l,hl,t.cat r⟩
  · intro l hl
    obtain ⟨j,hj,r⟩ := g.backward l hl
    obtain ⟨i,hi,t⟩ := h.backward j hj
    exact ⟨i,hi,t.cat r⟩

theorem Isolated.perm (p : Perm ℕ) (same : ∀ i, Away a i ↔ Away b (p i))
    (h : ∀ i, Away a i → Rigid N w i (p i)) : Isolated N w a b := by
  constructor
  · exact fun i hi => ⟨p i,(same i).mp hi,h i hi⟩
  · intro j hj
    obtain ⟨i,rfl⟩ := p.surjective j
    have d := (same i).mpr hj
    exact ⟨i,d,h i d⟩

theorem inside_front {p : Perm ℕ} (h : Mobile q p)
    (r : ∀ i ≥ 6, Rigid N w i (p i)) : Isolated N w 0 0 := by
  refine Isolated.perm p (fun i => ?_) (fun i hi => r _ (by unfold Away at hi; omega))
  constructor
  · intro m
    exact Or.inr (h.ge (by unfold Away at m; omega))
  · intro m
    have e := h.inv.ge (x := p i) (by unfold Away at m; omega)
    rw [Perm.inv_apply_self] at e
    exact Or.inr e

theorem rotations (l : a+6 ≤ q) :
    Isolated (binaryTable q) (zeros a) 0 a ∧
    Isolated (binaryTable q) (zeros (q-a)) a 0 := by
  have t := table_rotor (q := q) (by omega)
  have m : a ≤ q := by omega
  constructor
  · apply Isolated.perm (rotor m) _ (fun i _ => t.rigid m i)
    intro i
    rw [rotor_apply]
    unfold spin Away
    split_ifs <;> omega
  · apply Isolated.perm (rotor (Nat.sub_le q a)) _ (fun i _ => t.rigid (Nat.sub_le q a) i)
    intro i
    rw [rotor_apply]
    unfold spin Away
    split_ifs <;> omega

def cost (q : ℕ) := outsideCost q + 2*q
theorem carry [Fintype ι] (hq : 11 ≤ q) (size : Fintype.card ι + 8 ≤ q)
    (la : a+6 ≤ q) (lb : b+6 ≤ q) {u v : ι → ℕ}
    (hu : ∀ i, u i < q ∧ Away a (u i)) (hv : ∀ i, v i < q ∧ Away b (v i))
    (iu : Function.Injective u) (iv : Function.Injective v) :
    ∃ w, List.length w ≤ cost q ∧ Isolated (binaryTable q) w a b ∧
      Tight (binaryTable q) w (flag a) (flag b) ∧
      ∀ i, Rigid (binaryTable q) w (u i) (v i) := by
  let f := rotor (Nat.sub_le q a)
  let g := rotor (Nat.sub_le q b)
  have A (i) : DataSite q (f (u i)) := away_data la (hu i).1 (hu i).2
  have B (i) : DataSite q (g (v i)) := away_data lb (hv i).1 (hv i).2
  obtain ⟨p,h,e⟩ := Short.matching hq size A B (f.injective.comp iu) (g.injective.comp iv)
  obtain ⟨w,len,t,r⟩ := h.fwd.word
  have p' := inside_front h.fwd.mobile r
  refine ⟨_,?_,((rotations la).2.cat p').cat (rotations lb).1,((flag_tight la).2.cat t).cat (flag_tight lb).1,fun i => ?_⟩
  · simp only [cost,List.length_append,zeros,List.length_replicate]; omega
  have Z := table_rotor (q := q) (by omega)
  have z : Rigid (binaryTable q) (zeros b) (g (v i)) (v i) := by
    have J := Z.rigid (n := b) (by omega) (spin q (q-b) (v i))
    rw [spin_add (by omega),Nat.sub_add_cancel (by omega : b≤q),spin_full] at J
    exact J
  have L := r _ (A i).1
  rw [e] at L
  exact ((Z.rigid (Nat.sub_le q a) _).cat L).cat z

end Transport

end
end WSA
