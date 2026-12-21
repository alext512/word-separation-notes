import WSA.Transport.Polynomial

/-! Every outside index is reached when the outside list has odd length. The eight-place example. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Transport

variable {q x : ℕ}

theorem odd_shift (h : 11 ≤ q) (odd : (q-6)%2 = 1) (d : DataSite q x) :
    ∃ n < q-6, (shift h ^ n) x = 6 := by
  let n := if (x-6)%2 = 0 then (x-6)/2 else (x-6+(q-6))/2
  have p := ((mobile_shift h).pow n).mem x |>.mpr d
  unfold DataSite at d p
  have s : n < q-6 := by unfold n; split <;> omega
  have e : n*2 ≡ x-6 [MOD q-6] := by
    by_cases b : (x-6)%2 = 0
    · rw [show n*2=x-6 by unfold n; rw [if_pos b]; omega]
    · rw [show n*2=x-6+(q-6) by unfold n; rw [if_neg b]; omega]
      exact Nat.add_mod_right _ _
  have g : (shift h ^ n) x - 6 ≡ 0 [MOD q-6] := by
    apply Nat.ModEq.add_right_cancel' (n*2)
    rw [zero_add]
    exact (power_residue h d n).trans e.symm
  have z := g.eq_of_lt_of_lt (by omega) (by omega)
  exact ⟨n,s,by omega⟩

theorem concrete_shift (h : 11 ≤ q) :
    Tight (binaryTable q) (ones 3 ++ zeros (q-2)) front front ∧
    ∀ x ≥ 6, Rigid (binaryTable q) (ones 3 ++ zeros (q-2)) x (left2 q x) := by
  have r := table_rotor (q := q) (by omega)
  constructor
  · apply (move_front q).cat
    apply Tight.by_perm (rotor (Nat.sub_le q 2)) (r.rigid (Nat.sub_le q 2))
    intro i
    simp only [front,rotor_apply,Set.mem_insert_iff,Set.mem_singleton_iff]
    unfold spin
    split_ifs <;> omega
  intro i hi
  have a := perm_after_cell (ones_three q) (x := i) (by omega)
  have b := r.rigid (Nat.sub_le q 2) (pairFlip i)
  have e : spin q (q-2) (pairFlip i) = left2 q i := by
    rw [pair_formula]
    unfold spin left2
    split_ifs <;> omega
  exact e ▸ a.cat b

/-- An outside bit at index i goes to i−2 modulo eight. This holds for arbitrary simultaneous
assignments of the outside bits and includes the intermediate rows of the example. -/
theorem example_eight {ι : Type} (u : ι → ℕ) (hu : ∀ i, u i < 8) :
    Tight (binaryTable 14) (ones 3) (front ∪ Set.range fun i => 6+u i)
      ({2,4,6} ∪ Set.range fun i => if u i < 2 then u i else 6+u i) ∧
    Tight (binaryTable 14) (ones 3 ++ zeros 12) (front ∪ Set.range fun i => 6+u i)
      (front ∪ Set.range fun i => 6 + (u i + 6)%8) := by
  constructor
  · apply (move_front 14).add_range
    intro i
    have e : pairFlip (6+u i) = if u i < 2 then u i else 6+u i := by
      rw [pair_formula]
      split_ifs <;> omega
    rw [← e]
    exact perm_after_cell (ones_three 14) (by omega)
  · obtain ⟨t,r⟩ := concrete_shift (by decide : 11 ≤ 14)
    apply t.add_range
    intro i
    have e : left2 14 (6+u i) = 6 + (u i + 6)%8 := by
      have := hu i
      unfold left2
      split_ifs <;> omega
    rw [← e]
    exact r _ (by omega)

end Transport

end
end WSA
