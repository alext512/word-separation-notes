import WSA.Variation.Flag

/-! One-step descent with a factor q+1 only where rotation can matter. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {Q : Type} [Fintype Q] {T : Tab Q} {f : Equiv.Perm Q} {r x : Col Q}
  {q k j : ℕ} {A : Op Q} {F : ℕ → Space Q}

theorem shift_change (s : Spins T f) (p : Fixed f r) (a : ℕ) :
    (shiftOp f ^ a) (changeCol T r 0) = changeCol T r a := by
  simp only [changeCol,map_sub,p.pow,s.turn,pow_zero,Module.End.mul_apply,Module.End.one_apply]

theorem test_vector (s : Spins T f) (p : Fixed f r)
    (kill : Kills A (varFlag T r j)) (live : ¬ Kills A (varFlag T r (j+1))) :
    ∃ x ∈ varFlag T r (j+1), (∃ b : ℕ, A ((shiftOp f ^ b) x) ≠ 0) ∧
      ∀ a : ℕ, A ((shiftOp f ^ a) x) ≠ 0 →
        A (act T (turn a) r) ≠ A r ∨ ¬ Kills (A * act T (turn a)) (varFlag T r j) := by
  by_cases g : ∀ a, A (changeCol T r a) = 0
  · have u : ¬ ∀ i, Kills (A * act T (turn i)) (varFlag T r j) :=
      fun h => live (killed_flag kill g h)
    unfold Kills at u
    push_neg at u
    obtain ⟨b,y,m,ne⟩ := u
    refine ⟨_,flag_turn m 0,⟨b,?_⟩,fun a nz => Or.inr fun e => nz ?_⟩
    · simpa only [s.turn,pow_zero,Module.End.mul_apply,Module.End.one_apply] using ne
    · simpa only [s.turn,pow_zero,Module.End.mul_apply,Module.End.one_apply] using e _ m
  · push_neg at g
    obtain ⟨b,h⟩ := g
    refine ⟨_,flag_change T r j 0,⟨b,by rwa [shift_change s p]⟩,fun a nz => Or.inl ?_⟩
    rw [shift_change s p,changeCol,map_sub] at nz
    exact sub_ne_zero.mp nz

def fee (q k : ℕ) : ℚ := ((q+1:ℕ):ℚ)^k

theorem fee_one (q k : ℕ) : 1 ≤ fee q k :=
  one_le_pow₀ (by exact_mod_cast (show 1 ≤ q+1 by omega))

theorem fee_mono (q : ℕ) : Monotone (fee q) :=
  fun _ _ h => pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ q+1 by omega)) h

theorem fee_hit (size : Fintype.card Q ≤ q) (inv : Invar (shiftOp f) (F (j+1)))
    (kill : Kills A (F j)) (m : x ∈ F (j+1)) {b : ℕ}
    (hit : A ((shiftOp f ^ b) x) ≠ 0)
    {g : ℕ → ℚ} (nonneg : ∀ a, 0 ≤ g a)
    (pay : ∀ a : ℕ, A ((shiftOp f ^ a) x) ≠ 0 → 1 ≤ fee q (toll f F j) * g a) :
    1 ≤ fee q (toll f F (j+1)) * (Rotation.sample q).avg g := by
  rw [toll_succ]
  by_cases h : Exceptional f F j
  · rw [if_pos h,fee,pow_succ',mul_assoc,← Draw.avg_smul]
    apply Rotation.sample_hit
    · exact fun a => mul_nonneg (by positivity) (nonneg a)
    intro a
    obtain ⟨i,u,v⟩ := short_test size hit a
    exact ⟨i,u,pay _ v⟩
  · rw [if_neg h,Nat.add_zero,← Draw.avg_smul]
    apply Draw.le_avg
    intro a _
    apply pay
    rw [ordinary_layer inv h kill m]
    rwa [ordinary_layer inv h kill m] at hit

end
end WSA
