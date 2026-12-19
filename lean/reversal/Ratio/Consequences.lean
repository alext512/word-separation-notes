import Ratio.Transfer

/-! The elementary lower bound (6) and comparison with deterministic separation. -/
namespace WordSeparation.Ratio
open ReversalCore WordSeparation.Returns Real

variable {L n : ℕ}

theorem floor_bounds (h : 2^(scale*2) ≤ L) :
    ∃ n : ℕ, 2 ≤ n ∧ 2^(scale*n) ≤ L ∧ (n:ℝ) ≤ log L ∧ log L ≤ 2400000*n := by
  let m := Nat.log 2 L
  let n := m / scale
  have pm : scale*2 ≤ m := Nat.le_log_of_pow_le (by decide) h
  have hn : 2 ≤ n := by unfold n scale; unfold scale at pm; omega
  have l : scale*n ≤ m := Nat.mul_div_le _ _
  have g : m+1 ≤ 2400000*n := by unfold n scale; unfold scale at pm; omega
  have p := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) h
  have a : 2^(scale*n) ≤ L := (Nat.pow_le_pow_right (by decide) l).trans
    (Nat.pow_log_le_self _ (by omega))
  have b : L ≤ 2^(m+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le
  refine ⟨n,hn,a,?_,?_⟩
  · have u := Real.log_le_log (by positivity)
      (by exact_mod_cast a : (2:ℝ)^(scale*n) ≤ L)
    rw [log_pow] at u
    have d : 2*(n:ℝ) ≤ (↑(scale*n):ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right n (by decide : 2 ≤ scale)
    have v := mul_le_mul d two_low (by norm_num) (by positivity)
    linarith
  · have u := Real.log_le_log (by exact_mod_cast p)
      (by exact_mod_cast b : (L:ℝ) ≤ (2:ℝ)^(m+1))
    rw [log_pow] at u
    have v := mul_le_mul_of_nonneg_left two_high (Nat.cast_nonneg (α:=ℝ) (m+1))
    have z : ((m+1:ℕ):ℝ) ≤ 2400000*n := by exact_mod_cast g
    linarith

theorem elementary (h : 2^(scale*2) ≤ L) :
    (1/148800000:ℝ) * log L / log (log L) ≤ H L := by
  have l : 16 ≤ L := (show 2^4 ≤ L from
    (Nat.pow_le_pow_right (by decide) (by decide : 4 ≤ scale*2)).trans h)
  obtain ⟨n,hn,r,s,t⟩ := floor_bounds h
  have a := large hn (by omega : 0 < L) ((threshold hn).trans r)
  have b := (states_coarse hn).trans
    (mul_le_mul_of_nonneg_left (log_le_log (by positivity) s) (by norm_num))
  have c := a.trans_le (mul_le_mul_of_nonneg_left b (H_nonneg L))
  rw [div_le_iff₀ (by linarith [loglog_lower l] : 0 < log (log L:ℝ))]
  linarith

theorem elementary_asymptotic :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ L ≥ N, c * log L / log (log L) ≤ H L :=
  ⟨1/148800000,by norm_num,2^(scale*2),fun _ h => elementary h⟩

/-- Comparison with the cost of any one pair. This includes a maximizing
pair and permits the two input lengths to differ. -/
theorem compare_pair {u v : Word} (hn : 3 ≤ n) (hu : u.length = v.length)
    (diff : u ≠ v) (hd : IsD u v n)
    (h : (u.length:ℝ) * exp (601000*(log n)^2) ≤ L) :
    (1/124:ℝ) * n / log n ≤ H L := by
  cases n with
  | zero => omega
  | succ k =>
    have hk : 2 ≤ k := by omega
    have pos : 0 < u.length := by
      by_contra e
      exact diff ((List.length_eq_zero_iff.mp (by omega : u.length = 0)).trans
        (List.length_eq_zero_iff.mp (by omega : v.length = 0)).symm)
    have hard : ¬ DAtMost k u v := fun f => Nat.not_succ_le_self k (hd.2 k f)
    have f : hS k ≤ u.length :=
      (hS_spec _).2 _ ⟨_,_,identity_from_pair hu diff hard,rfl⟩
    have q := room_of_real (by omega : 2 ≤ k+1) h
    have mon : multiplier k ≤ multiplier (k+1) := by
      have g := lg_le (le_trans (Nat.le_succ k) (lg_ge (k+1)))
      exact (Nat.pow_le_pow_left (Nat.le_succ k) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    have lp := lt_of_lt_of_le (Nat.mul_pos pos (show 0 < multiplier (k+1) from
      Nat.pow_pos (by omega))) q
    have a := large hk lp ((Nat.mul_le_mul f mon).trans q)
    have b := (states_coarse hk).trans (mul_le_mul_of_nonneg_left
      (log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k :
        (k:ℝ) ≤ (↑(k+1:ℕ):ℝ))) (by norm_num))
    have w := a.trans_le (mul_le_mul_of_nonneg_left b (H_nonneg L))
    have c := log_lower (by omega : 2 ≤ k+1)
    rw [div_le_iff₀ (by linarith : 0 < log (↑(k+1:ℕ):ℝ))]
    have d : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    push_cast at *
    linarith

end WordSeparation.Ratio
