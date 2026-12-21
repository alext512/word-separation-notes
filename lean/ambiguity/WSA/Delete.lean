import WSA.ZeroSum

/-! The directed comparison in §3 by the specified disjoint closed subwalks. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Removal
open Finset
variable {Q : Type} [Fintype Q] {q p m : ℕ} {a b : Q} {X Y : Rel Q}

omit [Fintype Q] in
theorem join {d : ℕ → ℕ} {g : ℕ → Q} (T : Finset ℕ)
    (keep : ∀ i < m, rp X q (g i) (g (i+1)))
    (drop : ∀ i < m, 0 < d i ∧ d i ≤ q ∧ rp X (q-d i) (g i) (g (i+1))) :
    let t := ∑ i ∈ range m, if i ∈ T then d i else 0
    t ≤ m*q ∧ rp X (m*q-t) (g 0) (g m) := by
  dsimp only
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨le,r⟩ := ih (fun i l => keep _ (by omega)) (fun i l => drop _ (by omega))
    obtain ⟨_,s,v⟩ := drop m (Nat.lt_succ_self _)
    rw [Finset.sum_range_succ,Nat.succ_mul]
    by_cases h : m ∈ T
    · rw [if_pos h]
      refine ⟨by omega,?_⟩
      convert rp_join r v using 1
      omega
    · rw [if_neg h,add_zero]
      refine ⟨by omega,?_⟩
      convert rp_join r (keep m (Nat.lt_succ_self _)) using 1
      omega

theorem suffix (size : Fintype.card Q ≤ q) (pos : 0 < p) (pq : p ≤ q)
    (walk : rp X (2*q^2) a b) :
    ∃ t, q < t ∧ p ∣ t ∧ t ≤ 2*q^2 ∧ rp X (2*q^2-t) a b := by
  have eq : 2*q^2 = (2*q)*q := by ring
  rw [eq] at walk ⊢
  obtain ⟨f,l,r,e⟩ := rp_sequence walk
  let g (i : ℕ) := f (i*q)
  have keep (i : ℕ) (u : i < 2*q) : rp X q (g i) (g (i+1)) := by
    have le : i*q+q ≤ 2*q*q := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right q u
    simpa only [g,Nat.succ_mul] using e (i*q) q le
  have pieces (i : ℕ) :
      ∃ s, i < 2*q → 0 < s ∧ s ≤ q ∧ rp X (q-s) (g i) (g (i+1)) := by
    by_cases u : i < 2*q
    · obtain ⟨t,a,_,b,w⟩ := shorten size (keep i u) (d := 1) (by simp)
      exact ⟨t,fun _ => ⟨a,b,w⟩⟩
    exact ⟨0,fun h => (u h).elim⟩
  choose d drop using pieces
  obtain ⟨T,sub,s,dv⟩ := harvest d (range (2*q)) pos
  rw [card_range] at s
  have k : T.card ≤ ∑ i ∈ T, d i := by
    calc
      _ = ∑ _i ∈ T, 1 := by simp
      _ ≤ _ := sum_le_sum (fun i m => (drop i (mem_range.mp (sub m))).1)
  have result := join T keep drop
  dsimp only at result
  rw [← Finset.sum_filter,show (range (2*q)).filter (· ∈ T) = T by
    ext i; rw [mem_filter]; exact ⟨And.right,fun x => ⟨sub x,x⟩⟩] at result
  refine ⟨_,by show q < ∑ i ∈ T, d i; omega,dv,result.1,?_⟩
  simpa only [g,zero_mul,l,r] using result.2

theorem directed (size : Fintype.card Q ≤ q) (h : OnCycle X Y) :
    rp X q ⨾ X ⨾ rp X (2*q^2) ≤ rp X q ⨾ Y ⨾ rp X (2*q^2) := by
  rintro a e ⟨b,pre,c,edge,post⟩
  obtain ⟨z,i,p,hi,hp,pq,l,r,cy⟩ := hit_cycle size h pre
  obtain ⟨t,lo,pt,le,rest⟩ := suffix size hp pq post
  have ht : q-i < t := by omega
  obtain ⟨u,hzu,v,y,hvz⟩ := shared_directed
    (inf_le_left (a := X) (b := Y)) inf_le_right ht z z (rp_repeat cy pt)
  have left : rp X q a u := by
    simpa only [Nat.add_sub_of_le hi] using rp_join l hzu
  have mid : rp X 1 b c := by rw [rp_one]; exact edge
  have right := rp_join (rp_join (rp_join hvz r) mid) rest
  rw [show t-(q-i)-1+(q-i)+1+(2*q^2-t)=2*q^2 by omega] at right
  exact ⟨u,left,v,y,right⟩

end Removal

end
end WSA
