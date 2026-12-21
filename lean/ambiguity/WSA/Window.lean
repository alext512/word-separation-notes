import WSA.Match

/-! Tight transport between sets containing 101010, with separate fixed tail sites. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {ι : Type} {q k a b : ℕ} {S R : Finset ℕ}

/-- The window, including both endpoints, lies inside the linear list of working sites. -/
def Marked (k : ℕ) (S : Finset ℕ) : Prop :=
  ∃ a, a+6 ≤ k ∧ ∀ x, ¬ Away a x → (x ∈ S ↔ x ∈ flag a)

def Within (k : ℕ) (S : Finset ℕ) : Prop := ∀ i ∈ S, i < k

structure Block (k : ℕ) (S : Finset ℕ) : Prop where
  inside : Within k S
  room : S.card + 5 ≤ k
  marked : Marked k S

structure Good (k : ℕ) (S : Finset ℕ) : Prop extends Block k S where
  lo : 6 ≤ S.card
  hi : S.card + 6 ≤ k

theorem carry_pinned [Fintype ι] (hk : 11 ≤ k) (h : k ≤ q) (size : Fintype.card ι + 8 ≤ k)
    (la : a+6 ≤ k) (lb : b+6 ≤ k) {u v : ι → ℕ}
    (hu : ∀ i, u i < k ∧ Away a (u i)) (hv : ∀ i, v i < k ∧ Away b (v i))
    (iu : Function.Injective u) (iv : Function.Injective v) :
    ∃ w, Pins (binaryTable q) k w ∧ Tight (binaryTable q) w (flag a) (flag b) ∧
      ∀ i, Rigid (binaryTable q) w (u i) (v i) := by
  let L := Finset.Ico k q
  let f : L → ℕ := Subtype.val
  have lf (i : L) : k ≤ f i ∧ f i < q := Finset.mem_Ico.mp i.property
  have room : Fintype.card (ι ⊕ ↥L) + 8 ≤ q := by
    rw [Fintype.card_sum,Fintype.card_coe]
    unfold L
    rw [Nat.card_Ico]
    omega
  have ext {z : ι → ℕ} {d : ℕ} (ld : d+6 ≤ k)
      (hz : ∀ i, z i < k ∧ Away d (z i)) (iz : Function.Injective z) :
      (∀ i, Sum.elim z f i < q ∧ Away d (Sum.elim z f i)) ∧ Function.Injective (Sum.elim z f) := by
    constructor
    · rintro (i|i)
      · exact ⟨lt_of_lt_of_le (hz i).1 h,(hz i).2⟩
      · exact ⟨(lf i).2,Or.inr (ld.trans (lf i).1)⟩
    · exact iz.sumElim Subtype.val_injective (fun i j => ne_of_lt
        (lt_of_lt_of_le (hz i).1 (lf j).1))
  obtain ⟨A,C⟩ := ext la hu iu
  obtain ⟨B,D⟩ := ext lb hv iv
  obtain ⟨w,t,r⟩ := carry (hk.trans h) room (la.trans h) (lb.trans h) A B C D
  refine ⟨w,?_,t,fun i => r (.inl i)⟩
  intro i hi
  by_cases e : i < q
  · exact r (.inr ⟨i,Finset.mem_Ico.mpr ⟨hi,e⟩⟩)
  · exact (closed_table (hk.trans h)).word w i (by omega)

theorem carry_one (hk : 12 ≤ k) (h : k ≤ q) {i j : ℕ} (hi : i < k) (hj : j < k) :
    ∃ w, Pins (binaryTable q) k w ∧ Rigid (binaryTable q) w i j := by
  have sel (x : ℕ) : ∃ a, a+6 ≤ k ∧ Away a x := by
    by_cases g : x < 6
    · exact ⟨6,hk,Or.inl g⟩
    · exact ⟨0,by omega,Or.inr (by omega)⟩
  obtain ⟨a,ma,na⟩ := sel i
  obtain ⟨b,mb,nb⟩ := sel j
  obtain ⟨w,p,_,r⟩ := carry_pinned (by omega : 11 ≤ k) h
    (ι := Unit) (by simp; omega) ma mb (u := fun _ => i) (v := fun _ => j)
    (fun _ => ⟨hi,na⟩) (fun _ => ⟨hj,nb⟩)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)
  exact ⟨w,p,r ()⟩

theorem Marked.split (g : Marked k S) (e : Within k S) :
    ∃ (a : ℕ) (D : Finset ℕ), a+6 ≤ k ∧ D.card + 3 = S.card ∧
      (∀ i ∈ D, i < k ∧ Away a i) ∧ (S : Set ℕ) = flag a ∪ (D : Set ℕ) := by
  obtain ⟨a,l,h⟩ := g
  let I := Finset.Ico a (a+6)
  have non (i) : i ∉ I ↔ Away a i := by unfold I; rw [Finset.mem_Ico]; unfold Away; omega
  have inside (i) : i ∈ I ↔ ¬ Away a i := by simp [← non]
  have sub : S ∩ I = {a,a+2,a+4} := by
    ext x
    rw [Finset.mem_inter,inside]
    by_cases p : Away a x
    · simp only [Finset.mem_insert,Finset.mem_singleton,Away] at *
      omega
    · simp [p,h x p,flag]
  have three : (S ∩ I).card = 3 := by
    rw [sub]
    simp
  refine ⟨a,S \ I,l,?_,?_,?_⟩
  · rw [← three,Finset.card_sdiff_add_card_inter]
  · intro i hi
    obtain ⟨m,n⟩ := Finset.mem_sdiff.mp hi
    exact ⟨e i m,(non i).mp n⟩
  · ext i
    simp only [Set.mem_union,Finset.mem_coe,Finset.mem_sdiff,non]
    by_cases p : Away a i
    · have r : i ∉ flag a := by
        simp only [flag,Set.mem_insert_iff,Set.mem_singleton_iff]
        unfold Away at p
        omega
      simp [p,r]
    · simp [p,h i p]

theorem Block.travel (s : Block k S) (t : Block k R) (same : S.card = R.card)
    (hk : 11 ≤ k) (h : k ≤ q) : Route (binaryTable q) k ↑S ↑R := by
  obtain ⟨a,D,la,sa,ha,ea⟩ := s.marked.split s.inside
  obtain ⟨b,E,lb,sb,hb,eb⟩ := t.marked.split t.inside
  let z : ↥D ≃ ↥E := Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe]; omega)
  let u (i : D) := i.val
  let v (i : D) := (z i).val
  have room : Fintype.card ↥D + 8 ≤ k := by
    rw [Fintype.card_coe]
    have := s.room
    omega
  obtain ⟨w,p,t,r⟩ := carry_pinned hk h room la lb (u := u) (v := v)
    (fun i => ha _ i.property) (fun i => hb _ (z i).property)
    Subtype.val_injective (Subtype.val_injective.comp z.injective)
  have U : Set.range u = (D : Set ℕ) := by
    ext x
    exact ⟨by rintro ⟨i,rfl⟩; exact i.property, fun m => ⟨⟨x,m⟩,rfl⟩⟩
  have V : Set.range v = (E : Set ℕ) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact (z i).property
    · intro m
      exact ⟨z.symm ⟨x,m⟩,by simp [v]⟩
  refine ⟨w,p,?_⟩
  rw [ea,eb,← U,← V]
  exact t.add_range r

end
end WSA
