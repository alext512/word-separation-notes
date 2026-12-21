import WSA.Triples

/-! Labelled transport through an arbitrary six-site window. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {ι : Type} {q k x y a b : ℕ} {N : Tab ℕ} {S R : Set ℕ} {w : Word}

theorem Mobile.assign (hq : 11 ≤ q) {u v : ι → ℕ}
    (hu : ∀ i, DataSite q (u i)) (hv : ∀ i, DataSite q (v i))
    (iu : Function.Injective u) (iv : Function.Injective v)
    (dx : DataSite q x) (dy : DataSite q y) (ne : x ≠ y)
    (fx : ∀ i, u i ≠ x) (fy : ∀ i, u i ≠ y) (L : Finset ι) :
    ∃ f, Mobile q f ∧ ∀ i ∈ L, f (u i) = v i := by
  induction L using Finset.induction_on with
  | empty => exact ⟨1,.one _,by simp⟩
  | @insert i L hi ih =>
    obtain ⟨f,m,g⟩ := ih
    by_cases h : f (u i) = v i
    · refine ⟨f,m,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|e
      · exact h
      · exact g _ e
    have z := two_swaps hq ((m.mem _).mpr (hu i)) (hv i) h
      ((m.mem _).mpr dx) ((m.mem _).mpr dy) (f.injective.ne ne)
    refine ⟨_,z.mul m,fun j hj => ?_⟩
    rw [Perm.mul_apply,Perm.mul_apply,swap_apply_of_ne_of_ne
      (f.injective.ne (fx j)) (f.injective.ne (fy j))]
    rcases Finset.mem_insert.mp hj with rfl|e
    · exact swap_apply_left _ _
    have n : j ≠ i := fun t => hi (t ▸ e)
    have r : f (u j) ≠ v i := by rw [g j e]; exact iv.ne n
    rw [swap_apply_of_ne_of_ne (f.injective.ne (iu.ne n)) r,g j e]

theorem Mobile.matching [Fintype ι] (hq : 11 ≤ q) (size : Fintype.card ι + 8 ≤ q)
    {u v : ι → ℕ} (hu : ∀ i, DataSite q (u i)) (hv : ∀ i, DataSite q (v i))
    (iu : Function.Injective u) (iv : Function.Injective v) :
    ∃ f, Mobile q f ∧ ∀ i, f (u i) = v i := by
  let L := Finset.univ.image u
  have t : 1 < (Finset.Ico 6 q \ L).card := by
    have h := Finset.card_le_card_sdiff_add_card (s := Finset.Ico 6 q) (t := L)
    have l : L.card ≤ Fintype.card ι := Finset.card_image_le
    rw [Nat.card_Ico] at h
    omega
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp t
  simp only [Finset.mem_sdiff,Finset.mem_Ico,L,Finset.mem_image,Finset.mem_univ,true_and,
    not_exists] at hx hy
  obtain ⟨f,m,g⟩ := Mobile.assign hq hu hv iu iv hx.1 hy.1 ne hx.2 hy.2 Finset.univ
  exact ⟨f,m,fun i => g i (Finset.mem_univ i)⟩

theorem Tight.add_range (h : Tight N w S R) {u v : ι → ℕ}
    (rig : ∀ i, Rigid N w (u i) (v i)) :
    Tight N w (S ∪ Set.range u) (R ∪ Set.range v) := by
  apply Tight.of_survival
  · rw [after_union,h.out]
    congr 1
    ext j
    constructor
    · rintro ⟨x,⟨i,rfl⟩,p⟩
      exact ⟨i,((rig i).out.unique p).symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨u i,⟨i,rfl⟩,(rig i).path⟩
  · intro x hx
    obtain ⟨j,hj,e⟩ := h.survives _ (fun m => hx (Or.inl m))
    refine ⟨j,?_,e⟩
    rintro (p|⟨i,rfl⟩)
    · exact hj p
    · exact hx (Or.inr ⟨i,((rig i).into x e).symm⟩)

def flag (a : ℕ) : Set ℕ := {a,a+2,a+4}

def Away (a x : ℕ) : Prop := x < a ∨ a+6 ≤ x

theorem flag_rotate (l : a+6 ≤ q) (i : ℕ) :
    spin q a i ∈ flag a ↔ i ∈ front := by
  have r : flag a = {spin q a 0,spin q a 2,spin q a 4} := by
    rw [spin_up (by omega : 0+a<q),spin_up (by omega : 2+a<q),spin_up (by omega : 4+a<q)]
    simp [flag,Nat.add_comm]
  have e (x y : ℕ) : spin q a x = spin q a y ↔ x=y :=
    (rotor (show a ≤ q by omega)).injective.eq_iff
  rw [r]
  simp only [front,Set.mem_insert_iff,Set.mem_singleton_iff,e]

theorem flag_tight (l : a+6 ≤ q) :
    Tight (binaryTable q) (zeros a) front (flag a) ∧
    Tight (binaryTable q) (zeros (q-a)) (flag a) front := by
  have t := table_rotor (q := q) (by omega)
  have m : a ≤ q := by omega
  refine ⟨Tight.by_perm (rotor m) (t.rigid m) (flag_rotate l),
    Tight.by_perm (rotor (Nat.sub_le q a)) (t.rigid (Nat.sub_le q a)) (fun i => ?_)⟩
  rw [rotor_apply,← flag_rotate l,spin_add (by omega),Nat.sub_add_cancel m,spin_full]

theorem away_data (l : a+6 ≤ q) (m : x < q) (h : Away a x) :
    DataSite q (spin q (q-a) x) := by
  refine ⟨?_,spin_lt (Nat.sub_le q a) m⟩
  unfold Away at h
  unfold spin
  split_ifs <;> omega

theorem carry [Fintype ι] (hq : 11 ≤ q) (size : Fintype.card ι + 8 ≤ q)
    (la : a+6 ≤ q) (lb : b+6 ≤ q) {u v : ι → ℕ}
    (hu : ∀ i, u i < q ∧ Away a (u i)) (hv : ∀ i, v i < q ∧ Away b (v i))
    (iu : Function.Injective u) (iv : Function.Injective v) :
    ∃ w, Tight (binaryTable q) w (flag a) (flag b) ∧
      ∀ i, Rigid (binaryTable q) w (u i) (v i) := by
  let f := rotor (Nat.sub_le q a)
  let g := rotor (Nat.sub_le q b)
  have A (i) : DataSite q (f (u i)) := away_data la (hu i).1 (hu i).2
  have B (i) : DataSite q (g (v i)) := away_data lb (hv i).1 (hv i).2
  obtain ⟨p,h,e⟩ := Mobile.matching hq size A B (f.injective.comp iu) (g.injective.comp iv)
  obtain ⟨w,t,r⟩ := h.word
  refine ⟨_,((flag_tight la).2.cat t).cat (flag_tight lb).1,fun i => ?_⟩
  have Z := table_rotor (q := q) (by omega)
  have z : Rigid (binaryTable q) (zeros b) (g (v i)) (v i) := by
    have J := Z.rigid (n := b) (by omega) (spin q (q-b) (v i))
    rw [spin_add (by omega),Nat.sub_add_cancel (by omega : b≤q),spin_full] at J
    exact J
  have L := r _ (A i).1
  rw [e] at L
  exact ((Z.rigid (Nat.sub_le q a) _).cat L).cat z

end
end WSA
