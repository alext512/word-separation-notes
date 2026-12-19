import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! A Chebyshev test on a one-sided gap, by the recurrence alone. -/
namespace WordSeparation.Arithmetic.Moment
open Finset
noncomputable section

def T : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | d+2, x => 2*x*T (d+1) x - T d x

theorem recurrence (d : ℕ) (x : ℝ) : T (d+2) x = 2*x*T (d+1) x - T d x := by rw [T]

theorem invariant (d : ℕ) (x : ℝ) :
    (1-x^2)*(T d x)^2 + (T (d+1) x - x*T d x)^2 = 1-x^2 := by
  induction d with
  | zero => simp [T]
  | succ d ih =>
    rw [recurrence]
    linarith

theorem unit (d : ℕ) {x : ℝ} (h : x^2 ≤ 1) : (T d x)^2 ≤ 1 := by
  rcases h.lt_or_eq with e|e
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr e)
    linarith [invariant d x,sq_nonneg (T (d+1) x - x*T d x)]
  · induction d with
    | zero => simp [T]
    | succ d ih =>
      have u := invariant d x
      rw [e,sub_self,zero_mul,zero_add] at u
      rw [sub_eq_zero.mp (sq_eq_zero_iff.mp u),mul_pow,e,one_mul]
      exact ih

theorem growth (d : ℕ) {y : ℝ} (p : 0 ≤ y) :
    1 + (d:ℝ)^2*y ≤ T d (1+y) ∧
    (2*(d:ℝ)+1)*y ≤ T (d+1) (1+y)-T d (1+y) := by
  induction d with
  | zero => simp [T]
  | succ d ih =>
    have u : 1 + ((d:ℝ)+1)^2*y ≤ T (d+1) (1+y) := by linarith [ih.1,ih.2]
    have v : 1 ≤ T (d+1) (1+y) := by linarith [mul_nonneg (sq_nonneg ((d:ℝ)+1)) p]
    rw [Nat.cast_succ,recurrence]
    exact ⟨u,by linarith [ih.2,mul_le_mul_of_nonneg_left v p]⟩

/-- Only the consequence of a degree bound needed to extract a power moment. -/
def Degree (d : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ (l : ℕ) (w : ℕ → ℝ), (∀ j ≤ d, ∑ x ∈ range l, w x * (x:ℝ)^j = 0) →
    ∑ x ∈ range l, w x * f x = 0

namespace Degree

variable {d e : ℕ} {f g : ℝ → ℝ}

theorem mono (h : Degree d f) (de : d ≤ e) : Degree e f :=
  fun l w a => h l w (fun _ le => a _ (le.trans de))

theorem const (a : ℝ) : Degree 0 (fun _ => a) := by
  intro l w h
  have t := h 0 le_rfl
  simp only [pow_zero,mul_one] at t
  rw [← sum_mul,t,zero_mul]

theorem ident : Degree 1 (fun z => z) := by
  intro l w h
  simpa only [pow_one] using h 1 le_rfl

theorem sub (hf : Degree d f) (hg : Degree d g) : Degree d (fun x => f x - g x) := by
  intro l w h
  simp only [mul_sub,sum_sub_distrib,hf l w h,hg l w h,sub_self]

theorem scale (hf : Degree d f) (a : ℝ) : Degree d (fun x => a * f x) := by
  intro l w h
  simp only [mul_left_comm (w _) a,← mul_sum,hf l w h,mul_zero]

theorem mul (hf : Degree d f) (hg : Degree e g) : Degree (d+e) (fun x => f x * g x) := by
  intro l w h
  simp_rw [← mul_assoc]
  apply hg l (fun x => w x * f x)
  intro j hj
  have z := hf l (fun x => w x * (x:ℝ)^j) (by
    intro i hi
    simp only [mul_assoc,← pow_add]
    exact h _ (by omega))
  simpa only [mul_right_comm _ _ (f _)] using z

theorem pow (hf : Degree d f) (b : ℕ) : Degree (d*b) (fun x => f x ^ b) := by
  induction b with
  | zero => simpa using const 1
  | succ b ih =>
    simp only [Nat.mul_succ,pow_succ]
    exact ih.mul hf

theorem cheb (d : ℕ) (hf : Degree 1 f) : Degree d (fun x => T d (f x)) := by
  induction d using Nat.twoStepInduction with
  | zero => exact const 1
  | one => exact hf
  | more d ih j =>
    simp only [recurrence]
    have a := (hf.scale 2).mul j
    rw [show 1+(d+1)=d+2 by omega] at a
    exact a.sub (ih.mono (by omega))

theorem affine (b m : ℝ) : Degree 1 (fun x => b - m*x) :=
  ((const b).mono (by decide : 0 ≤ 1)).sub (ident.scale m)

end Degree

end
end WordSeparation.Arithmetic.Moment
