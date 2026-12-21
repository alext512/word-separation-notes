import WSA.Delete
import Mathlib.Data.Fintype.Prod

/-! Both records and disjoint deletion for the three comparisons of Lemma 3. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Boundary
variable {Q : Type} [Fintype Q] {q p n : ℕ} {a b : Q} {X Y R A B : Rel Q}

theorem records (size : Fintype.card Q ≤ q) (pos : 0 < p) (room : q*p ≤ n)
    (f : ℕ → Q) : ∃ i j, i < j ∧ j ≤ n ∧ f i = f j ∧ i % p = j % p := by
  let g (i : ℕ) : Q × Fin p := (f i,⟨i % p,Nat.mod_lt _ pos⟩)
  obtain ⟨xs,len,mem⟩ := cover (Q := Q × Fin p)
  rw [Fintype.card_prod,Fintype.card_fin] at len
  obtain ⟨i,j,lt,le,e⟩ := collision xs
    (len.le.trans ((Nat.mul_le_mul_right _ size).trans room)) g (fun _ _ => mem _)
  exact ⟨i,j,lt,le,congrArg Prod.fst e,congrArg (fun x => x.2.val) e⟩

theorem blocks (size : Fintype.card Q ≤ q) (walk : rp R n a b)
    (pos : 0 < p) (room : q*p ≤ n) :
    ∃ t, p ≤ t ∧ p ∣ t ∧ t ≤ n ∧ rp R (n-t) a b := by
  obtain ⟨f,s,e,seg⟩ := rp_sequence walk
  obtain ⟨i,j,a,b,v,r⟩ := records size pos room f
  have d := (Nat.modEq_iff_dvd' a.le).mp (show Nat.ModEq p i j from r)
  refine ⟨j-i,Nat.le_of_dvd (by omega) d,d,by omega,?_⟩
  have x := seg 0 i (by omega)
  have y := seg j (n-j) (by omega)
  rw [s,Nat.zero_add,v] at x
  rw [Nat.add_sub_of_le b,e] at y
  rw [show n-(j-i)=i+(n-j) by omega]
  exact rp_join x y

theorem first_replace (size : Fintype.card Q ≤ q) (h : OnCycle X Y)
    (a : X ⊓ Y ≤ A) (b : X ⊓ Y ≤ B) :
    middle X A q ⨾ rp (middle X A q) (q^2) ≤
    middle X B q ⨾ rp (middle X A q) (q^2) := by
  rintro s e ⟨c,⟨u,pre,v,edge,tail⟩,post⟩
  obtain ⟨z,i,p,hi,hp,pq,l,r,cy⟩ := hit_cycle size h pre
  have room : q*p ≤ q^2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ pq
  obtain ⟨t,lo,dv,le,rest⟩ := blocks size post hp room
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

theorem lemma_three (size : Fintype.card Q ≤ q) (h : OnCycle X Y) :
    let C := rp X (2*q+1)
    let E := middle X Y q
    (rp C (q^2) ⨾ C ⨾ rp E (q^2) = rp C (q^2) ⨾ E ⨾ rp E (q^2)) ∧
    (rp E (q^2) ⨾ C ⨾ rp C (q^2) = rp E (q^2) ⨾ E ⨾ rp C (q^2)) ∧
    rp X q ⨾ X ⨾ rp X (2*q^2) ≤ rp X q ⨾ Y ⨾ rp X (2*q^2) := by
  refine ⟨cyclic_conversion size h,?_,Removal.directed size h⟩
  have op := congrArg opp (cyclic_conversion size h.opp)
  simpa only [opp_comp,opp_rp,opp_middle,opp_opp,comp_assoc] using op

end Boundary

end
end WSA
