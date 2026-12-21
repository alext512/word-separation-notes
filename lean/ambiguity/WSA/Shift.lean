import WSA.Mobile

/-! Move the six-bit pattern two positions, then rotate back. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {q x : ℕ}

def left2 (q x : ℕ) :=
  if x < 6 ∨ q ≤ x then x else if x < 8 then q + x - 8 else x-2

def right2 (q x : ℕ) :=
  if x < 6 ∨ q ≤ x then x else if q ≤ x+2 then x+8-q else x+2

def shift (h : 11 ≤ q) : Equiv.Perm ℕ where
  toFun := left2 q
  invFun := right2 q
  left_inv := by
    intro x
    unfold left2 right2
    split_ifs <;> omega
  right_inv := by
    intro x
    unfold left2 right2
    split_ifs <;> omega

theorem shift_apply (h : 11 ≤ q) (x : ℕ) : shift h x = left2 q x := rfl
theorem unshift_apply (h : 11 ≤ q) (x : ℕ) : (shift h)⁻¹ x = right2 q x := rfl

theorem move_front (q : ℕ) : Tight (binaryTable q) (ones 3) front {2,4,6} := by
  apply Tight.of_survival
  · ext y
    unfold after image
    rw [ones_three]
    change (∃ i ∈ front, ∃ t, cell 2 i t ∧ pairFlip t = y) ↔ y ∈ ({2,4,6} : Set ℕ)
    constructor
    · rintro ⟨i,m,t,e,rfl⟩
      simp only [front,Set.mem_insert_iff,Set.mem_singleton_iff,cell,pair_formula] at *
      split_ifs <;> omega
    · intro m
      have e : y=2 ∨ y=4 ∨ y=6 := by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using m
      rcases e with rfl|rfl|rfl
      · exact ⟨4,by simp [front],2,by simp [cell],by decide⟩
      · exact ⟨4,by simp [front],4,by simp [cell],by decide⟩
      · exact ⟨0,by simp [front],0,by simp [cell],by decide⟩
  · intro i hi
    have ne : i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 4 := by simpa [front] using hi
    let j := if i=5 then 3 else i
    refine ⟨pairFlip j,?_,?_⟩
    · have h : pairFlip j ≠ 2 ∧ pairFlip j ≠ 4 ∧ pairFlip j ≠ 6 := by
        by_cases e : i = 5
        · subst i; decide
        rw [show j=i from if_neg e,pair_formula]
        split_ifs <;> omega
      simpa using h
    · rw [ones_three]
      exact ⟨j,by unfold cell j; split_ifs <;> omega,rfl⟩

theorem mobile_shift (h : 11 ≤ q) : Mobile q (shift h) := by
  have r := table_rotor (q := q) (by omega)
  have f : Tight (binaryTable q) (zeros (q-2)) {2,4,6} front := by
    apply Tight.by_perm (rotor (Nat.sub_le q 2)) (r.rigid (Nat.sub_le q 2))
    intro i
    simp only [front,rotor_apply,Set.mem_insert_iff,Set.mem_singleton_iff]
    unfold spin
    split_ifs <;> omega
  refine ⟨fun i e => ?_,ones 3 ++ zeros (q-2),(move_front q).cat f,?_⟩
  · unfold DataSite at e
    rw [shift_apply,left2]
    split_ifs <;> omega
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

theorem first_three (h : 11 ≤ q) : Mobile q (cycle3 6 7 8) := by
  have g : Mobile q (cycle3 8 9 10) := mobile_triple h
  have t := (mobile_shift h).conj g
  have a : shift h 8 = 6 := by rw [shift_apply,left2]; split_ifs <;> omega
  have b : shift h 9 = 7 := by rw [shift_apply,left2]; split_ifs <;> omega
  have c : shift h 10 = 8 := by rw [shift_apply,left2]; split_ifs <;> omega
  rwa [a,b,c] at t

/-- Triples starting at an even site. The third site may wrap to 6. -/
theorem even_three (h : 11 ≤ q) (n : ℕ) (le : 6+2*n+1 < q) :
    Mobile q (cycle3 (6+2*n) (6+2*n+1) (if 6+2*n+2=q then 6 else 6+2*n+2)) := by
  induction n with
  | zero =>
    rw [if_neg (by omega)]
    exact first_three h
  | succ n ih =>
    have prev := ih (by omega)
    rw [if_neg (by omega)] at prev
    have t := (mobile_shift h).inv.conj prev
    have e₁ : (shift h)⁻¹ (6+2*n) = 6+2*(n+1) := by
      rw [unshift_apply,right2]; split_ifs <;> omega
    have e₂ : (shift h)⁻¹ (6+2*n+1) = 6+2*(n+1)+1 := by
      rw [unshift_apply,right2]; split_ifs <;> omega
    have e₃ : (shift h)⁻¹ (6+2*n+2) =
        if 6+2*(n+1)+2=q then 6 else 6+2*(n+1)+2 := by
      rw [unshift_apply,right2]; split_ifs <;> omega
    rwa [e₁,e₂,e₃] at t

end
end WSA
