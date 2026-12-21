import WSA.Transport.Polynomial
import WSA.Enumeration

/-! Count operations in units of the polynomial bound for a single marked-vector move. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Journey

open Transport

variable {N : Tab ℕ} {S R U : Set ℕ} {k q a b j : ℕ} {D E : Finset ℕ}

def Reach (N : Tab ℕ) (k q a : ℕ) (S R : Set ℕ) : Prop :=
  ∃ w, List.length w ≤ a*cost q ∧ Pins N k w ∧ after N w S = R

def Travel (N : Tab ℕ) (k q a : ℕ) (S R : Set ℕ) : Prop :=
  ∃ w, List.length w ≤ a*cost q ∧ Pins N k w ∧ Tight N w S R

theorem Reach.weaken (h : Reach N k q a S R) (l : a ≤ b) : Reach N k q b S R := by
  obtain ⟨w,m,p,e⟩ := h
  exact ⟨w,m.trans (Nat.mul_le_mul_right _ l),p,e⟩

theorem Travel.weaken (h : Travel N k q a S R) (l : a ≤ b) : Travel N k q b S R := by
  obtain ⟨w,m,p,e⟩ := h
  exact ⟨w,m.trans (Nat.mul_le_mul_right _ l),p,e⟩

theorem Travel.reach (h : Travel N k q a S R) : Reach N k q a S R := by
  obtain ⟨w,m,p,e⟩ := h
  exact ⟨w,m,p,e.out⟩

theorem Reach.cat (h : Reach N k q a S R) (g : Reach N k q b R U) :
    Reach N k q (a+b) S U := by
  obtain ⟨w,l,p,e⟩ := h
  obtain ⟨v,m,r,t⟩ := g
  exact ⟨w++v,by rw [List.length_append, Nat.add_mul]; omega,p.cat r,
    by rw [after_append,e,t]⟩

theorem Travel.cat (h : Travel N k q a S R) (g : Travel N k q b R U) :
    Travel N k q (a+b) S U := by
  obtain ⟨w,l,p,e⟩ := h
  obtain ⟨v,m,r,t⟩ := g
  exact ⟨w++v,by rw [List.length_append,Nat.add_mul]; omega,p.cat r,e.cat t⟩

theorem Travel.refl (N : Tab ℕ) (k q a : ℕ) (S : Set ℕ) : Travel N k q a S S :=
  ⟨[],Nat.zero_le _,.nil _ _,.nil _ _⟩

theorem Reach.one (hk : 12 ≤ k) (h : k ≤ q) {i j : ℕ} (a : i < k) (b : j < k) :
    Reach (binaryTable q) k q 1 {i} {j} := by
  obtain ⟨w,l,p,r⟩ := Transport.one hk h a b
  exact ⟨w,by simpa using l,p,r.fwd⟩

theorem Reach.one_rev (hk : 12 ≤ k) (h : k ≤ q) {i j : ℕ} (a : i < k) (b : j < k) :
    Reach (revTab (binaryTable q)) k q 1 {i} {j} := by
  obtain ⟨w,l,p,r⟩ := Transport.one hk h b a
  exact ⟨w.reverse,by simpa using l,p.rev,r.rev.fwd⟩

theorem Travel.same (hk : 11 ≤ k) (h : k ≤ q) (d : Block k D) (e : Block k E)
    (same : D.card = E.card) : Travel (binaryTable q) k q 1 ↑D ↑E := by
  simpa only [Travel,one_mul] using mobility hk h d.inside e.inside d.marked e.marked same

theorem Travel.dual (hk : 11 ≤ k) (h : k ≤ q) (d : Within k D) (e : Within k E)
    (md : DualMarked k D) (me : DualMarked k E) (same : D.card = E.card) :
    Travel (revTab (binaryTable q)) k q 1 ↑D ↑E := by
  simpa only [Travel,one_mul] using mobility_rev hk h d e md me same

theorem Travel.local_step (hq : 6 ≤ q) (h : k ≤ q) (hj : j+3 < k)
    (out : image (cell j) S = R)
    (inv : image (opp (cell j)) Rᶜ = Sᶜ) : Travel (binaryTable q) k q 1 S R := by
  obtain ⟨w,l,p⟩ := Transport.local_word hq (lt_of_lt_of_le hj h)
  exact ⟨w,by rw [one_mul,l]; exact cell_cost hq,local_pins p hj,
    by rw [after,p,out],by rw [back_rev,after,rev_path,p,inv]⟩

theorem Reach.local_step (hq : 6 ≤ q) (h : k ≤ q) (hj : j+3 < k)
    (out : image (cell j) S = R) : Reach (binaryTable q) k q 1 S R := by
  obtain ⟨w,l,p⟩ := Transport.local_word hq (lt_of_lt_of_le hj h)
  exact ⟨w,by rw [one_mul,l]; exact cell_cost hq,local_pins p hj,by rw [after,p,out]⟩

theorem Reach.dual_step (hq : 6 ≤ q) (h : k ≤ q) (hj : j+3 < k)
    (out : image (opp (cell j)) S = R) : Reach (revTab (binaryTable q)) k q 1 S R := by
  obtain ⟨w,l,p⟩ := Transport.local_word hq (lt_of_lt_of_le hj h)
  exact ⟨w.reverse,by rw [one_mul,List.length_reverse,l]; exact cell_cost hq,
    (local_pins p hj).rev,by rw [after,rev_path,p,out]⟩

end Journey

end
end WSA
