import WSA.Mean.Matrix
import WSA.Variation.Telescope

/-! The powers of the mean and exact probabilities for words sampled in independent steps. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Mean

open Matrix Function Cycles ReversalCore Rotation
variable {Q : Type} [Fintype Q] [DecidableEq Q] {T : Tab Q} {P : Perm Q}
    {q t n : ℕ} {U V : Draw Word}

def mix (T : Tab Q) (D : Draw Word) : Matrix Q Q ℚ :=
  Matrix.of fun i j => D.avg (fun w => wordMatrix T w i j)

def law (q : ℕ) := (sample (q^2-1)).map turn

omit [DecidableEq Q] in
theorem mix_apply (T : Tab Q) (D : Draw Word) (x : Col Q) (i : Q) :
    (mix T D *ᵥ x) i = D.avg (fun w => act T w x i) := by
  simp only [Matrix.mulVec,dotProduct,mix,Matrix.of_apply,wordMatrix,
    act_apply,Draw.avg_sum,mul_comm _ (x _),Draw.avg_smul]

theorem mix_sample (s : Spins T P) (size : Fintype.card Q ≤ q) :
    mix T ((sample q).map turn) = step T P := by
  apply Matrix.ext_of_mulVec_single
  intro j
  funext i
  rw [mix_apply,action s size]
  rfl

theorem mix_law (s : Spins T P) (size : Fintype.card Q ≤ q) (hq : 2 ≤ q) :
    mix T (law q) = step T P := mix_sample s (size.trans (show q ≤ q^2-1 by
      have z : q+1 ≤ q^2 := by nlinarith
      omega))

omit [DecidableEq Q] in
theorem mix_cat (T : Tab Q) (U V : Draw Word) :
    mix T (U.zip V (· ++ ·)) = mix T U * mix T V := by
  ext i j
  rw [Matrix.mul_apply,mix,mix,mix,Matrix.of_apply,Draw.avg_zip]
  simp only [word_cat,Matrix.mul_apply,Draw.avg_sum,Draw.avg_smul,Matrix.of_apply,
    mul_comm _ (V.avg _)]

theorem mix_power (T : Tab Q) (D : Draw Word) (n : ℕ) :
    mix T (trials D n) = mix T D ^ n := by
  induction n with
  | zero =>
    ext i j
    simp [mix,trials,wordMatrix,Matrix.one_apply]
  | succ n ih => rw [trials,mix_cat,ih,pow_succ']

theorem mix_trial (T : Tab Q) (q n : ℕ) :
    mix T ((trial q n).map word) = mix T ((sample q).map turn) ^ n := by
  induction n with
  | zero =>
    ext i j
    simp [mix,trial,Draw.avg_map,word,wordMatrix,Matrix.one_apply]
  | succ n ih =>
    rw [trial,pow_succ',← ih,← mix_cat]
    rfl

theorem mean_good (s : Spins T P) (e : EU T) : Good (step T P) := by
  rw [← mix_sample s (le_refl (Fintype.card Q))]
  constructor
  · intro i j
    rw [mix,Matrix.of_apply]
    apply Draw.le_avg
    intro w _
    exact Nat.cast_nonneg _
  · intro k i j
    rw [← mix_power,mix,Matrix.of_apply]
    apply Draw.avg_le
    intro w _
    change (val T w i j : ℚ) ≤ 1
    exact_mod_cast e w i j

def live (T : Tab Q) (w : Word) : ℚ := if ∃ i j, Path T w i j then 1 else 0

def mass (M : Matrix Q Q ℚ) := ∑ i, ∑ j, M i j

omit [DecidableEq Q] in
theorem live_le (T : Tab Q) (w : Word) : live T w ≤ mass (wordMatrix T w) := by
  have pos (i j : Q) : 0 ≤ wordMatrix T w i j := Nat.cast_nonneg _
  have row (i : Q) : 0 ≤ ∑ j, wordMatrix T w i j := sum_nonneg (fun _ _ => pos _ _)
  unfold live
  split
  · rename_i h
    obtain ⟨i,j,p⟩ := h
    have a : 1 ≤ wordMatrix T w i j := by
      change 1 ≤ (val T w i j : ℚ)
      exact_mod_cast (show 1 ≤ val T w i j from (support _ _ _ _).mpr p)
    exact a.trans ((single_le_sum (fun j _ => pos i j) (mem_univ j)).trans
      (single_le_sum (fun i _ => row i) (mem_univ i)))
  · exact sum_nonneg fun i _ => row i

omit [DecidableEq Q] in
theorem live_bound (T : Tab Q) (D : Draw Word) : D.avg (live T) ≤ mass (mix T D) := by
  have t := D.avg_mono (f := live T) (g := fun w => mass (wordMatrix T w))
    (fun w _ => live_le T w)
  simpa only [mass,Draw.avg_sum,mix,Matrix.of_apply] using t

theorem survival_le (s : Spins T P) (size : Fintype.card Q ≤ q) (hq : 2 ≤ q) (n : ℕ) :
    (trials (law q) n).avg (live T) ≤ mass (step T P ^ n) := by
  simpa only [mix_power,mix_law s size hq] using live_bound T (trials (law q) n)

end Mean

end
end WSA
