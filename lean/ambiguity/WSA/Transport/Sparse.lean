import WSA.Transport.Labels

/-! Arbitrary sparse instructions in either table, with or without a fixed protected tail. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Transport

variable {ι : Type} {q k a b : ℕ}

theorem carry_pinned [Fintype ι] (hk : 11 ≤ k) (h : k ≤ q) (size : Fintype.card ι + 8 ≤ k)
    (la : a+6 ≤ k) (lb : b+6 ≤ k) {u v : ι → ℕ}
    (hu : ∀ i, u i < k ∧ Away a (u i)) (hv : ∀ i, v i < k ∧ Away b (v i))
    (iu : Function.Injective u) (iv : Function.Injective v) :
    ∃ w, List.length w ≤ cost q ∧ Isolated (binaryTable q) w a b ∧
      Pins (binaryTable q) k w ∧ Tight (binaryTable q) w (flag a) (flag b) ∧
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
  obtain ⟨w,len,iso,t,r⟩ := carry (hk.trans h) room (la.trans h) (lb.trans h) A B C D
  refine ⟨w,len,iso,?_,t,fun i => r (.inl i)⟩
  intro i hi
  by_cases e : i < q
  · exact r (.inr ⟨i,Finset.mem_Ico.mpr ⟨hi,e⟩⟩)
  · exact (closed_table (hk.trans h)).word w i (by omega)


theorem clear_six [Fintype ι] (size : 6*(Fintype.card ι+1) ≤ k) (u : ι → ℕ) :
    ∃ a, a+6 ≤ k ∧ ∀ i, Away a (u i) := by
  let F : ι → ℕ := fun i => u i / 6
  have n : ¬ Finset.range (Fintype.card ι+1) ⊆ Finset.univ.image F := by
    intro e
    have z := (Finset.card_le_card e).trans Finset.card_image_le
    rw [Finset.card_range, Finset.card_univ] at z
    omega
  obtain ⟨r,h,m⟩ := Finset.not_subset.mp n
  rw [Finset.mem_range] at h
  refine ⟨6*r,by omega,fun i => ?_⟩
  have z : u i / 6 ≠ r := fun eq => m (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩)
  unfold Away
  omega

/-- All labels, including any intentionally moved protected sites, are isolated at both ends.
Taking k=q makes the choice of which labels move completely unrestricted. -/
theorem sparse [Fintype ι] (hk : 11 ≤ k) (h : k ≤ q) (size : 6*(Fintype.card ι+1) ≤ k)
    {u v : ι → ℕ} (hu : ∀ i, u i < k) (hv : ∀ i, v i < k)
    (iu : Function.Injective u) (iv : Function.Injective v) :
    ∃ w, List.length w ≤ cost q ∧ Pins (binaryTable q) k w ∧
      ∀ i, Rigid (binaryTable q) w (u i) (v i) := by
  obtain ⟨a,ma,na⟩ := clear_six size u
  obtain ⟨b,mb,nb⟩ := clear_six size v
  obtain ⟨w,l,_,p,_,r⟩ := carry_pinned hk h (by omega : Fintype.card ι+8 ≤ k) ma mb
    (u := u) (v := v) (fun i => ⟨hu i,na i⟩) (fun i => ⟨hv i,nb i⟩) iu iv
  exact ⟨w,l,p,r⟩

theorem sparse_rev [Fintype ι] (hk : 11 ≤ k) (h : k ≤ q) (size : 6*(Fintype.card ι+1) ≤ k)
    {u v : ι → ℕ} (hu : ∀ i, u i < k) (hv : ∀ i, v i < k)
    (iu : Function.Injective u) (iv : Function.Injective v) :
    ∃ w, List.length w ≤ cost q ∧ Pins (revTab (binaryTable q)) k w ∧
      ∀ i, Rigid (revTab (binaryTable q)) w (u i) (v i) := by
  obtain ⟨w,l,p,r⟩ := sparse hk h size hv hu iv iu
  exact ⟨w.reverse, by simpa using l, p.rev, fun i => (r i).rev⟩

theorem one (hk : 12 ≤ k) (h : k ≤ q) {i j : ℕ} (a : i < k) (b : j < k) :
    ∃ w, List.length w ≤ cost q ∧ Pins (binaryTable q) k w ∧
      Rigid (binaryTable q) w i j := by
  obtain ⟨w,l,p,r⟩ := sparse (by omega : 11 ≤ k)
    h (ι := Unit) (by simp; omega) (u := fun _ => i) (v := fun _ => j)
    (fun _ => a) (fun _ => b) (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)
  exact ⟨w,l,p,r ()⟩

end Transport

end
end WSA
