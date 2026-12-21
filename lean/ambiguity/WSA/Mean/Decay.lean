import WSA.Mean.OrderLaw

/-! Exponential decay from independent opportunities to draw a fixed killing word. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Mean

open Matrix ReversalCore Rotation
variable {Q : Type} [Fintype Q] [DecidableEq Q] {T : Tab Q} {P : Perm Q}

omit [DecidableEq Q] in
theorem live_le_one (T : Tab Q) (w : Word) : live T w ≤ 1 := by
  unfold live
  split <;> norm_num

omit [DecidableEq Q] in
theorem live_mul (T : Tab Q) (u v : Word) : live T (u++v) ≤ live T u * live T v := by
  by_cases h : ∃ i j, Path T u i j
  · rw [show live T u = 1 from if_pos h,one_mul]
    exact drop_prefix T _ _
  · rw [show live T u = 0 from if_neg h,zero_mul]
    exact (drop_suffix T u v).trans_eq (if_neg h)

omit [DecidableEq Q] in
theorem live_trials (T : Tab Q) (D : Draw Word) (k : ℕ) :
    (trials D k).avg (live T) ≤ (D.avg (live T)) ^ k := by
  induction k with
  | zero => rw [trials,Draw.avg_certain,pow_zero]; exact live_le_one _ _
  | succ k ih =>
    rw [trials,Draw.avg_zip,pow_succ]
    have a (v : Word) :
        (trials D k).avg (fun w => live T (v++w)) ≤ D.avg (live T) ^ k * live T v := by
      refine le_trans (Draw.avg_mono _ (g := fun w => live T v * live T w)
        (fun w _ => live_mul T _ _)) ?_
      rw [Draw.avg_smul,mul_comm]
      exact mul_le_mul_of_nonneg_right ih (live_nonneg T v)
    exact (D.avg_mono (fun v _ => a v)).trans_eq (D.avg_smul _ _)

omit [DecidableEq Q] in
theorem live_blocks (T : Tab Q) (D : Draw Word) (m k : ℕ) :
    (trials D k).avg (live T) ≤ ((trials D m).avg (live T)) ^ (k/m) := by
  have b := live_trials T (trials D m) (k/m)
  rw [trials_repeat] at b
  refine le_trans ?_ b
  conv => lhs; rw [← Nat.mod_add_div k m]
  rw [trials_concat]
  exact Draw.avg_le (fun w _ => Draw.avg_mono _ fun v _ => drop_prefix T w v)

theorem byOrder_decay (s : Spins T P) (e : EU T) (kill : ¬ CompletePaths T) :
    ∃ m, 0 < m ∧
      let r := (trials (byOrder P) m).avg (live T)
      0 ≤ r ∧ r < 1 ∧ ∀ k i j, (step T P ^ k) i j ≤ r ^ (k/m) := by
  obtain ⟨m,l,v,a,b⟩ := draw_killing s kill
  refine ⟨m,l,Draw.le_avg (fun _ _ => live_nonneg _ _),?_,?_⟩
  · have u := Draw.avg_strict (D := trials (byOrder P) m) (f := live T) (g := fun _ => 1)
      (fun x _ => live_le_one _ x) a (by rw [b]; exact zero_lt_one)
    rwa [Draw.avg_const] at u
  · intro k i j
    rw [← byOrder_mean s,← mix_power]
    exact (entry_le e _ i j).trans (live_blocks T _ m k)

end Mean

end
end WSA
