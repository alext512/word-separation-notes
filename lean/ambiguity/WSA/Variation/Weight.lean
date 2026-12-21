import WSA.Variation.System

/-! An integral positive weight of size q^(16(t+1)) for complete and incomplete tables. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {Q : Type} [Fintype Q] {T : Tab Q} {f : Equiv.Perm Q} {q t n : ℕ}

theorem weight_bound (hq : 2 ≤ q) (ht : t ≤ q) (hn : n ≤ t+2) :
    q*(q*(n.factorial * (Marking.entryBound q)^n)) ≤ q^(16*(t+1)) := by
  have large : n ≤ q^2 := by nlinarith
  have bound : Marking.entryBound q ≤ q^5 := by
    unfold Marking.entryBound
    have e : 2 ≤ q^3 := hq.trans (le_self_pow₀ (by omega) (by decide))
    have g : 2 + q^3 ≤ q*q^3 := by nlinarith
    calc
      _ = q*(2+q^3) := by ring
      _ ≤ q*(q*q^3) := Nat.mul_le_mul_left _ g
      _ = q^5 := by ring
  calc
    _ ≤ q*(q*((q^2)^n * (q^5)^n)) := by
      exact Nat.mul_le_mul_left q (Nat.mul_le_mul_left q (Nat.mul_le_mul
        ((Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left large _))
        (Nat.pow_le_pow_left bound _)))
    _ = q^(1+(1+(2*n+5*n))) := by simp only [pow_add,pow_one,pow_mul]
    _ ≤ q^(16*(t+1)) := Nat.pow_le_pow_right (by omega) (by omega)

theorem weight_equation (hq : 2 ≤ q) (ht : t ≤ q) (size : Fintype.card Q ≤ q)
    (s : Spins T f) (p : PrimeCycles f t) (e : EU T) (st : Strong T) :
    ∃ (r : Col Q) (c : ℚ), Equation T f q r c ∧ 0 ≤ c ∧ (∀ i, 0 < r i) ∧
      BoundedCol (q^(16*(t+1))) r := by
  rcases isEmpty_or_nonempty Q with empty | nonempty
  · exact ⟨0,0,⟨fun i => isEmptyElim i,fun i => isEmptyElim i⟩,le_rfl,
      fun i => isEmptyElim i,fun i => isEmptyElim i⟩
  obtain ⟨M,small⟩ := Marking.exists p
  have card : Fintype.card M.Keys ≤ t+2 := by
    simp only [Marking.Keys,Fintype.card_option,Fintype.card_coe]
    omega
  have pos : 1 ≤ q := by omega
  obtain ⟨v,d,hd,bd,sys⟩ := integerRay (M.system T q) (M.system_kernel s e st size)
    (M.system_bound e size pos) none
    (by unfold Marking.entryBound; exact Nat.mul_pos pos (by omega))
  have sol := M.from_system s e st size v (by intro a; rw [sys]; simp)
  have atRoot : M.rebuild T q v M.root.val = d := by
    rw [M.at_rep s e st size]
    change M.system T q v none = d
    rw [sys]
    simp
  obtain ⟨c,r⟩ := sol.sign s e st (i := M.root.val) (by rwa [atRoot])
  exact ⟨_,_,sol,c,r,(M.rebuild_bound e size bd).mono (weight_bound hq ht card)⟩

structure Weight (T : Tab Q) (f : Equiv.Perm Q) (q t : ℕ) (r : Col Q) : Prop where
  fixed : Fixed f r
  drift : driftMean T q r ≤ r
  pos : ∀ i, 0 < r i
  bound : BoundedCol (q^(16*(t+1))) r

theorem integral_weight (hq : 2 ≤ q) (ht : t ≤ q) (size : Fintype.card Q ≤ q)
    (s : Spins T f) (p : PrimeCycles f t) (e : EU T) (st : Strong T) :
    ∃ r : Col Q, Weight T f q t r := by
  obtain ⟨r,c,h,g,u,v⟩ := weight_equation hq ht size s p e st
  exact ⟨r,h.fixed,fun i => le_trans (le_add_of_nonneg_right g) (h.mean i).le,u,v⟩

end
end WSA
