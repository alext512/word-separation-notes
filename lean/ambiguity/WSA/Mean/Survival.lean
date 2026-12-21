import WSA.Mean.Singular

/-! The exact finite survival sum, half-death time and power decay for an incomplete table. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Mean

open Matrix Function Cycles ReversalCore Rotation
variable {Q : Type} [Fintype Q] [DecidableEq Q] {T : Tab Q} {P : Perm Q}
    {q t n : ℕ} {D : Draw Word}

theorem trials_concat (D : Draw Word) (a b : ℕ) (f : Word → ℚ) :
    (trials D (a+b)).avg f =
      (trials D a).avg (fun w => (trials D b).avg (fun v => f (w++v))) := by
  induction a generalizing f with
  | zero => simp [trials]
  | succ a ih =>
    rw [Nat.succ_add,trials,trials,Draw.avg_zip,Draw.avg_zip]
    apply Draw.avg_congr
    intro w _
    simpa only [List.append_assoc] using ih (f := fun z => f (w++z))

theorem trials_repeat (D : Draw Word) (a b : ℕ) (f : Word → ℚ) :
    (trials (trials D a) b).avg f = (trials D (a*b)).avg f := by
  induction b generalizing f with
  | zero => simp [trials]
  | succ b ih =>
    rw [trials,Draw.avg_zip,Nat.mul_succ,Nat.add_comm,trials_concat]
    exact Draw.avg_congr _ fun w _ => ih _

theorem trial_eq (q n : ℕ) (f : Word → ℚ) :
    (trial (q^2-1) n).avg (fun l => f (word l)) = (trials (law q) n).avg f := by
  induction n generalizing f with
  | zero => simp [trials,trial,word]
  | succ n ih =>
    rw [trial,trials,Draw.avg_zip,Draw.avg_zip,law,Draw.avg_map]
    exact Draw.avg_congr _ (fun a _ => ih (fun v => f (turn a ++ v)))

def survival (T : Tab Q) (q n : ℕ) := (trials (law q) n).avg (live T)

omit [DecidableEq Q] in
theorem live_nonneg (T : Tab Q) (u : Word) : 0 ≤ live T u := by
  unfold live
  split <;> norm_num

omit [DecidableEq Q] in
theorem drop_prefix (T : Tab Q) (u v : Word) : live T (u++v) ≤ live T v := by
  unfold live
  split
  · rename_i h
    obtain ⟨i,j,h⟩ := h
    obtain ⟨x,_,a⟩ := (by rw [path_append] at h; exact h : ∃ k, Path T u i k ∧ Path T v k j)
    rw [if_pos (show ∃ i j, Path T v i j from ⟨_,_,a⟩)]
  · split <;> norm_num

omit [DecidableEq Q] in
theorem drop_suffix (T : Tab Q) (u v : Word) : live T (u++v) ≤ live T u := by
  unfold live
  split
  · rename_i h
    obtain ⟨i,j,h⟩ := h
    obtain ⟨x,a,_⟩ := (by rw [path_append] at h; exact h : ∃ k, Path T u i k ∧ Path T v k j)
    rw [if_pos (show ∃ i j, Path T u i j from ⟨_,_,a⟩)]
  · split <;> norm_num

omit [DecidableEq Q] in
theorem decreasing (T : Tab Q) (q : ℕ) : Antitone (survival T q) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [survival,trials,Draw.avg_zip]
  exact Draw.avg_le (fun w _ => Draw.avg_mono _ fun v _ => drop_prefix T w v)

theorem sum_survival (s : Spins T P) (e : EU T) (kill : ¬ CompletePaths T)
    (cy : PrimeCycles P t) (size : Fintype.card Q ≤ q) (hq : 2 ≤ q) (n : ℕ) :
    (∑ k ∈ range n, survival T q k) ≤ (Fintype.card Q : ℚ)^3 * (q:ℚ)^t :=
  (sum_le_sum (fun k _ => survival_le s size hq k)).trans
    ((incomplete_estimates s e kill cy size (by omega)).2.2 n)

theorem half_death (s : Spins T P) (e : EU T) (kill : ¬ CompletePaths T)
    (cy : PrimeCycles P t) (size : Fintype.card Q ≤ q) (hq : 2 ≤ q)
    (large : 2*q^3*q^t ≤ n) : survival T q n ≤ 1/2 := by
  have qp : 0 < q := by omega
  have p : 0 < (n:ℚ) := by exact_mod_cast (show 0 < n from lt_of_lt_of_le (by positivity) large)
  have a : ∑ _k ∈ range n, survival T q n ≤ (Fintype.card Q:ℚ)^3 * (q:ℚ)^t :=
    (sum_le_sum (fun k m => decreasing T q (mem_range.mp m).le)).trans
      (sum_survival s e kill cy size hq n)
  rw [sum_const,card_range,nsmul_eq_mul] at a
  apply le_of_mul_le_mul_left _ p
  apply a.trans
  have l : 2 * (Fintype.card Q : ℚ)^3 * (q:ℚ)^t ≤ n := by
    exact_mod_cast (Nat.mul_le_mul_right (q^t)
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left size 3))).trans large
  linarith

omit [DecidableEq Q] in
theorem geometric (a : survival T q n ≤ 1/2) (k : ℕ) :
    survival T q (n*k) ≤ (1/2:ℚ)^k := by
  let R (v : Word) := live T v = 0
  have pers : ∀ u v z, R v → R (u++v++z) := by
    intro u v z h
    exact le_antisymm (((drop_suffix T _ _).trans (drop_prefix T u v)).trans_eq h)
      (live_nonneg _ _)
  have miss : missed R = live T := by
    funext w
    unfold missed R live
    split <;> simp_all
  rw [survival,← trials_repeat,← miss]
  exact amplify pers (by rw [miss]; exact a) k

omit [DecidableEq Q] in
theorem entry_le (e : EU T) (D : Draw Word) (i j : Q) : mix T D i j ≤ D.avg (live T) := by
  rw [mix,Matrix.of_apply]
  apply Draw.avg_mono
  intro w _
  change (val T w i j : ℚ) ≤ _
  unfold live
  split
  · exact_mod_cast e w i j
  · rename_i h
    have t : val T w i j = 0 := Nat.eq_zero_of_not_pos
      (fun p => h ⟨i,j,(support _ _ _ _).mp p⟩)
    simp [t]

theorem decay (s : Spins T P) (e : EU T) (kill : ¬ CompletePaths T)
    (cy : PrimeCycles P t) (size : Fintype.card Q ≤ q) (hq : 2 ≤ q)
    (k : ℕ) (i j : Q) :
    (step T P ^ k) i j ≤ (1/2:ℚ)^(k/(2*q^3*q^t)) := by
  have b := entry_le e (trials (law q) k) i j
  rw [mix_power,mix_law s size hq] at b
  exact b.trans ((decreasing T q (Nat.mul_div_le k _)).trans
    (geometric (half_death s e kill cy size hq le_rfl) _))

end Mean

end
end WSA
