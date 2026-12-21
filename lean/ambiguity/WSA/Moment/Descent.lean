import WSA.Moment.Grouped
import WSA.Factors.Count
import WSA.Variation.Trial

/-! The q-step change estimate for V1's exact distribution using the second moment proof. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Moment

open ReversalCore Rotation
variable {Q : Type} [Fintype Q] {T : Tab Q} {P : Perm Q} {q t j n : ℕ}
    {r x : Col Q} {u : Word} {b : ℕ}

theorem sample_eq (hq : 2 ≤ q) : sample (q^2-1) = draw q := by
  have e : q^2-1+1 = q^2 := Nat.sub_add_cancel (by nlinarith)
  rw [draw,← e]
  simp only [Nat.add_sub_cancel,rolls,sample]

theorem coordinate (T : Tab Q) (P : Perm Q) (u : Word) (x : Col Q) (i : Q) (a : ℕ) :
    (act T u ((shiftOp P ^ a) x) i : ℝ) =
      value P (fun j => (val T u i j : ℝ)) (fun j => (x j : ℝ)) 0 a := by
  simp [act_apply,shift_power_apply,value]

theorem test (h : PrimeCycles P t) (size : Fintype.card Q ≤ q) (hq : 2 ≤ q)
    (w : act T u ((shiftOp P ^ b) x) ≠ 0) :
    1 ≤ ((q+1:ℕ):ℚ) * (sample (q^2-1)).avg
      (fun a => if act T u ((shiftOp P ^ a) x) ≠ 0 then 1 else 0) := by
  obtain ⟨i,nz⟩ := Function.ne_iff.mp w
  change act T u ((shiftOp P ^ b) x) i ≠ 0 at nz
  let v (a : ℕ) : ℚ := if act T u ((shiftOp P ^ a) x) ≠ 0 then 1 else 0
  let y (a : ℕ) := act T u ((shiftOp P ^ a) x) i
  have z : 1 / ((q+1:ℕ):ℝ) ≤
      mean q (fun a => if (y a:ℝ) ≠ 0 then 1 else 0) := by
    have H := spectrum h size (by omega) (fun j => (val T u i j : ℝ))
      (fun j => (x j : ℝ)) 0
    simp only [y,coordinate]
    apply H.hit
    refine ⟨b,?_⟩
    rw [← coordinate]
    exact_mod_cast nz
  have l : 1 / ((q+1:ℕ):ℝ) ≤ mean q (fun a => (v a : ℝ)) := by
    refine z.trans (mono _ ?_)
    intro a
    unfold v
    split
    · rename_i e
      rw [if_pos (show act T u ((shiftOp P ^ a) x) ≠ 0 from
        fun t => e (by simp [y,t]))]
      simp
    · split <;> simp
  rw [cast_avg,← sample_eq hq,div_le_iff₀ (by positivity),mul_comm] at l
  change 1 ≤ ((q+1:ℕ):ℚ) * (sample (q^2-1)).avg v
  exact_mod_cast l

theorem descent (cy : PrimeCycles P t) (size : Fintype.card Q ≤ q) (hq : 2 ≤ q)
    (p : Fixed P r) (s : Spins T P) (kill : Kills (act T u) (varFlag T r j))
    (m : x ∈ varFlag T r (j+1)) (w : act T u ((shiftOp P ^ b) x) ≠ 0)
    {g : ℕ → ℚ} (nonneg : ∀ a, 0 ≤ g a)
    (pay : ∀ a : ℕ, act T u ((shiftOp P ^ a) x) ≠ 0 → 1 ≤ fee q (toll P (varFlag T r) j) * g a) :
    1 ≤ fee q (toll P (varFlag T r) (j+1)) * (sample (q^2-1)).avg g := by
  rw [toll_succ]
  by_cases e : Exceptional P (varFlag T r) j
  · rw [if_pos e,fee,pow_succ',mul_assoc,← Draw.avg_smul]
    refine (test cy size hq w).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    apply Draw.avg_mono
    intro a _
    split
    · exact pay a (by assumption)
    · exact mul_nonneg (by positivity) (nonneg a)
  · rw [if_neg e,Nat.add_zero,← Draw.avg_smul]
    apply Draw.le_avg
    intro a _
    apply pay
    rw [ordinary_layer (flag_shift s p _) e kill m]
    rwa [ordinary_layer (flag_shift s p _) e kill m] at w

theorem chance_layer (cy : PrimeCycles P t) (size : Fintype.card Q ≤ q) (hq : 2 ≤ q)
    (s : Spins T P) (p : Fixed P r) (l : j ≤ n)
    (live : ¬ Kills (act T u) (varFlag T r j)) :
    1 ≤ fee q (toll P (varFlag T r) j) * prob T r (q^2-1) n u := by
  induction j generalizing n u with
  | zero =>
    exact False.elim (live (by intro x m; simp [varFlag] at m; rw [m,map_zero]))
  | succ j ih =>
    by_cases h : Kills (act T u) (varFlag T r j)
    · cases n with
      | zero => omega
      | succ n =>
        obtain ⟨x,m,⟨b,w⟩,good⟩ := test_vector s p h live
        rw [prob_succ]
        refine descent cy size hq p s h m w (next_nonneg _ _ _ _ _) ?_
        intro a nz
        unfold nextProb
        split
        · rw [mul_one]; exact fee_one _ _
        · rename_i same
          have g := (good a nz).resolve_left same
          rw [← act_cat] at g
          exact ih (by omega) g
    · exact (ih (Nat.le_of_succ_le l) h).trans (mul_le_mul_of_nonneg_right
        (fee_mono q (toll_mono P (varFlag T r) (Nat.le_succ j))) (prob_nonneg _ _ _ _ _))

theorem chance (cy : PrimeCycles P t) (size : Fintype.card Q ≤ q) (hq : 2 ≤ q)
    (s : Spins T P) (p : Fixed P r) (live : ¬ Settled T r q u) :
    1 ≤ fee q t * prob T r (q^2-1) q u :=
  (chance_layer cy size hq s p le_rfl live).trans (mul_le_mul_of_nonneg_right
    (fee_mono q (Factors.variation cy s p q)) (prob_nonneg _ _ _ _ _))

end Moment

end
end WSA
