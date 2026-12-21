import WSA.Transport.Spelling

/-! The shift is a two-place rotation of the q−6 outside sites. Its inverse costs at most q(q+1). -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Transport

variable {q x : ℕ}

theorem shift_residue (h : 11 ≤ q) (d : DataSite q x) :
    shift h x - 6 + 2 ≡ x - 6 [MOD q-6] := by
  obtain ⟨le,lt⟩ := d
  by_cases small : x < 8
  · have e : shift h x - 6 + 2 = x-6+(q-6) := by
      rw [shift_apply,left2]
      split_ifs <;> omega
    rw [e]
    exact Nat.add_mod_right _ _
  · have e : shift h x - 6 + 2 = x-6 := by
      rw [shift_apply,left2]
      split_ifs <;> omega
    rw [e]

theorem power_residue (h : 11 ≤ q) (d : DataSite q x) (n : ℕ) :
    (shift h ^ n) x - 6 + n*2 ≡ x - 6 [MOD q-6] := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply,Nat.succ_mul,add_comm (n*2),← add_assoc]
    have p := shift_residue h (((mobile_shift h).pow n).mem x |>.mpr d)
    exact (p.add_right _).trans ih

theorem shift_period (h : 11 ≤ q) : shift h ^ (q-6) = 1 := by
  ext x
  change _ = x
  let f := shift h ^ (q-6)
  have m := (mobile_shift h).pow (q-6)
  by_cases d : DataSite q x
  · have z : (q-6)*2 ≡ 0 [MOD q-6] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    have r : f x-6 ≡ x-6 [MOD q-6] := by
      rw [← add_zero (f x-6)]
      exact (z.symm.add_left _).trans (power_residue h d _)
    have a : DataSite q (f x) := (m.mem x).mpr d
    unfold DataSite at d a
    have e := r.eq_of_lt_of_lt (by omega) (by omega)
    change f x = x
    omega
  · exact m.fixed _ d

theorem shift_word (h : 11 ≤ q) : Spells q (q+1) (shift h) := by
  have r := table_rotor (q := q) (by omega)
  have f : Tight (binaryTable q) (zeros (q-2)) {2,4,6} front := by
    apply Tight.by_perm (rotor (Nat.sub_le q 2)) (r.rigid (Nat.sub_le q 2))
    intro i
    simp only [front,rotor_apply,Set.mem_insert_iff,Set.mem_singleton_iff]
    unfold spin
    split_ifs <;> omega
  refine ⟨(mobile_shift h).fixed,ones 3 ++ zeros (q-2),?_,(move_front q).cat f,?_⟩
  · simp [zeros,ones]; omega
  · intro i hi
    have a := perm_after_cell (ones_three q) (x := i) (by omega)
    have b := r.rigid (Nat.sub_le q 2) (pairFlip i)
    have e : spin q (q-2) (pairFlip i) = shift h i := by
      by_cases i6 : i=6
      · subst i
        rw [show pairFlip 6 = 0 by decide,shift_apply]
        unfold spin left2
        split_ifs <;> omega
      by_cases i7 : i=7
      · subst i
        rw [show pairFlip 7 = 1 by decide,shift_apply]
        unfold spin left2
        split_ifs <;> omega
      have z : pairFlip i = i := by rw [pair_formula]; split_ifs <;> omega
      rw [z,shift_apply]
      unfold spin left2
      split_ifs <;> omega
    exact e ▸ a.cat b

def shiftCost (q : ℕ) := q*(q+1)

theorem short_shift (h : 11 ≤ q) : Short q (shiftCost q) (shift h) := by
  apply (shift_word h).period (k := q-7)
  · rw [show q-7+1=q-6 by omega,shift_period]
  · exact Nat.le_mul_of_pos_left _ (by omega)
  · exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

theorem first_three (h : 11 ≤ q) : Short q (8+2*shiftCost q) (cycle3 6 7 8) := by
  have g : Short q 8 (cycle3 8 9 10) := shorten_triple h
  have t := (short_shift h).conj g
  have a : shift h 8 = 6 := by rw [shift_apply,left2]; split_ifs <;> omega
  have b : shift h 9 = 7 := by rw [shift_apply,left2]; split_ifs <;> omega
  have c : shift h 10 = 8 := by rw [shift_apply,left2]; split_ifs <;> omega
  rwa [a,b,c] at t

def evenCost (q n : ℕ) := 8+(n+1)*(2*shiftCost q)

/-- Triples starting at an even site. The third site may wrap to 6. -/
theorem even_three (h : 11 ≤ q) (n : ℕ) (le : 6+2*n+1 < q) :
    Short q (evenCost q n) (cycle3 (6+2*n) (6+2*n+1) (if 6+2*n+2=q then 6 else 6+2*n+2)) := by
  induction n with
  | zero =>
    rw [if_neg (by omega)]
    simpa [evenCost] using first_three h
  | succ n ih =>
    have prev := ih (by omega)
    rw [if_neg (by omega)] at prev
    have t := (short_shift h).inv.conj prev
    have e₁ : (shift h)⁻¹ (6+2*n) = 6+2*(n+1) := by
      rw [unshift_apply,right2]; split_ifs <;> omega
    have e₂ : (shift h)⁻¹ (6+2*n+1) = 6+2*(n+1)+1 := by
      rw [unshift_apply,right2]; split_ifs <;> omega
    have e₃ : (shift h)⁻¹ (6+2*n+2) =
        if 6+2*(n+1)+2=q then 6 else 6+2*(n+1)+2 := by
      rw [unshift_apply,right2]; split_ifs <;> omega
    rw [e₁,e₂,e₃] at t
    rw [evenCost,Nat.succ_mul,← add_assoc]
    exact t

end Transport

end
end WSA
