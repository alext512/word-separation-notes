import WSA.Walks

/-!
Two conversions of local agreement to whole-relation comparisons.
The directed construction samples the suffix at the first multiple of p
strictly larger than q. This avoids extracting a sequence of zero sums.
-/
namespace WSA
open ReversalCore
open scoped Classical
noncomputable section

variable {Q : Type} {X Y R A B : Rel Q} {q : ℕ}

def middle (X A : Rel Q) (q : ℕ) := rp X q ⨾ A ⨾ rp X q

theorem middle_same (X : Rel Q) (q : ℕ) : middle X X q = rp X (2*q+1) := by
  rw [show 2*q+1=q+(1+q) by omega,rp_add,rp_add X 1,rp_one]
  rfl

theorem opp_middle (X A : Rel Q) (q : ℕ) :
    opp (middle X A q) = middle (opp X) (opp A) q := by
  simp only [middle,opp_comp,opp_rp,comp_assoc]

theorem shared_middle (x : R ≤ X) (a : R ≤ A) (q : ℕ) :
    rp R (2*q+1) ≤ middle X A q := by
  rw [← middle_same]
  exact comp_mono (rp_mono x _) (comp_mono a (rp_mono x _))

theorem shared_insertion (x : R ≤ X) (a : R ≤ A) (b : R ≤ B)
    {i t : ℕ} (hi : i ≤ q) (ht : 1 ≤ t) :
    rp R ((2*q+1)*t) ≤
      rp X (q-i) ⨾ B ⨾ rp X q ⨾ rp (middle X A q) (t-1) ⨾ rp X i := by
  have len : (2*q+1)*t = q-i+(1+(q+((2*q+1)*(t-1)+i))) := by
    have e : (2*q+1)*t = (2*q+1)*(t-1)+(2*q+1) := by
      rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel ht]
    omega
  rw [len,rp_add,rp_add R 1,rp_one,rp_add R q,rp_add R ((2*q+1)*(t-1)),rp_mul]
  exact comp_mono (rp_mono x _) (comp_mono b (comp_mono (rp_mono x _)
    (comp_mono (rp_mono (shared_middle x a q) _) (rp_mono x _))))

theorem shared_directed (x : R ≤ X) (y : R ≤ Y) {k t : ℕ} (ht : k < t) :
    rp R t ≤ rp X k ⨾ Y ⨾ rp X (t-k-1) := by
  have len : t = k+(1+(t-k-1)) := by omega
  conv => lhs; rw [len,rp_add,rp_add R 1,rp_one]
  exact comp_mono (rp_mono x _) (comp_mono y (rp_mono x _))

variable [Fintype Q]

theorem directed_conversion (size : Fintype.card Q ≤ q) (h : OnCycle X Y) :
    rp X q ⨾ X ⨾ rp X (2*q^2) ≤ rp X q ⨾ Y ⨾ rp X (2*q^2) := by
  rintro a e ⟨b,pre,c,edge,post⟩
  obtain ⟨z,i,p,hi,hp,pq,l,r,cy⟩ := hit_cycle size h pre
  let d := (q/p+1)*p
  have large : q < d := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have small : d ≤ q+q := by
    unfold d
    rw [Nat.succ_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) pq
  have room : q*d ≤ 2*q^2 := by
    calc
      _ ≤ q*(q+q) := Nat.mul_le_mul_left _ small
      _ = _ := by ring
  obtain ⟨t,lo,dv,le,rest⟩ := shorten size post room
  have pt : p ∣ t := dvd_trans (dvd_mul_left p (q/p+1)) dv
  have ht : q-i < t := by omega
  obtain ⟨u,hzu,v,y,hvz⟩ := shared_directed
    (inf_le_left (a := X) (b := Y)) inf_le_right ht z z (rp_repeat cy pt)
  have left : rp X q a u := by
    simpa only [Nat.add_sub_of_le hi] using rp_join l hzu
  have mid : rp X 1 b c := by rw [rp_one]; exact edge
  have right := rp_join (rp_join (rp_join hvz r) mid) rest
  rw [show t-(q-i)-1+(q-i)+1+(2*q^2-t)=2*q^2 by omega] at right
  exact ⟨u,left,v,y,right⟩

/-- Replace the first middle block when all following blocks have its old form. -/
theorem first_replace (size : Fintype.card Q ≤ q) (h : OnCycle X Y)
    (a : X ⊓ Y ≤ A) (b : X ⊓ Y ≤ B) :
    middle X A q ⨾ rp (middle X A q) (q^2) ≤
    middle X B q ⨾ rp (middle X A q) (q^2) := by
  rintro s e ⟨c,⟨u,pre,v,edge,tail⟩,post⟩
  obtain ⟨z,i,p,hi,hp,pq,l,r,cy⟩ := hit_cycle size h pre
  have room : q*p ≤ q^2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ pq
  obtain ⟨t,lo,dv,le,rest⟩ := shorten size post room
  have ht : 1 ≤ t := hp.trans_le lo
  have loop := rp_repeat cy (dvd_mul_of_dvd_right dv (2*q+1))
  obtain ⟨u',zu,v',uv,c',vc,d,blocks,dz⟩ := shared_insertion inf_le_left a b hi ht z z loop
  have start : rp X q s u' := by
    simpa only [Nat.add_sub_of_le hi] using rp_join l zu
  have back : rp X q d u := by
    simpa only [Nat.add_sub_of_le hi] using rp_join dz r
  have moved : middle X A q d c := ⟨u,back,v,edge,tail⟩
  have next : rp (middle X A q) 1 d c := by rw [rp_one]; exact moved
  have last := rp_join (rp_join blocks next) rest
  rw [show t-1+1+(q^2-t)=q^2 by omega] at last
  exact ⟨c',⟨u',start,v',uv,vc⟩,last⟩

theorem last_replace (size : Fintype.card Q ≤ q) (h : OnCycle X Y)
    (a : X ⊓ Y ≤ A) (b : X ⊓ Y ≤ B) :
    rp (middle X A q) (q^2) ⨾ middle X A q ≤
    rp (middle X A q) (q^2) ⨾ middle X B q := by
  rw [← opp_le,opp_comp,opp_comp,opp_rp,opp_middle,opp_middle]
  exact first_replace size h.opp (fun i j => a j i) (fun i j => b j i)

theorem cyclic_conversion (size : Fintype.card Q ≤ q) (h : OnCycle X Y) :
    let C := rp X (2*q+1)
    let D := middle X Y q
    rp C (q^2) ⨾ C ⨾ rp D (q^2) = rp C (q^2) ⨾ D ⨾ rp D (q^2) := by
  dsimp only
  rw [← middle_same]
  apply le_antisymm
  · rw [← comp_assoc,← comp_assoc (rp (middle X X q) (q^2)) (middle X Y q)]
    exact comp_mono (last_replace size h inf_le_left inf_le_right) le_rfl
  · exact comp_mono le_rfl (first_replace size h inf_le_right inf_le_left)

theorem reverse_conversion (size : Fintype.card Q ≤ q) (h : OnCycle X Y) :
    let C := rp X (2*q+1)
    let D := middle X Y q
    rp D (q^2) ⨾ C ⨾ rp C (q^2) = rp D (q^2) ⨾ D ⨾ rp C (q^2) := by
  dsimp only
  rw [← middle_same]
  apply le_antisymm
  · exact comp_mono le_rfl (first_replace size h inf_le_left inf_le_right)
  · rw [← comp_assoc,← comp_assoc (rp (middle X Y q) (q^2)) (middle X X q)]
    exact comp_mono (last_replace size h inf_le_right inf_le_left) le_rfl

end
end WSA
