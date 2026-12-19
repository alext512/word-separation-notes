import Arithmetic.Chebyshev
import Mathlib.Tactic.FieldSimp

/-! A signed power moment from an isolated positive coefficient. -/
namespace WordSeparation.Arithmetic.Moment
open Finset
noncomputable section

def point (n a H : ℕ) (x : ℝ) := 1 + ((H:ℝ) - 2*(x-a))/n
def test (n a H d b : ℕ) (x : ℝ) :=
  (1-2*(x-a))*(T d (point n a H x))^(2*b)

variable {n a H d b i : ℕ} {c : ℕ → ℤ}

theorem point_affine (n a H : ℕ) : Degree 1 (point n a H) := by
  have v : point n a H = fun x => (1 + ((H:ℝ) + 2*a)/n) - (2/n)*x := by
    funext x
    unfold point
    ring
  rw [v]
  exact Degree.affine _ _

theorem test_degree (n a H d b : ℕ) : Degree (1 + d*(2*b)) (test n a H d b) := by
  have g : Degree 1 (fun x : ℝ => 1-2*(x-a)) := by
    have e : (fun x : ℝ => 1-2*(x-a)) = fun x => (1+2*(a:ℝ))-2*x := by
      funext x
      ring
    rw [e]
    exact Degree.affine _ _
  exact g.mul ((Degree.cheb d (point_affine n a H)).pow _)

theorem peak (p : 0 < n) (size : n ≤ d^2*H) (a b : ℕ) :
    (2:ℝ)^(2*b) ≤ test n a H d b a := by
  have pn : (0:ℝ) < n := by exact_mod_cast p
  have v := (growth d (by positivity : 0 ≤ (H:ℝ)/n)).1
  have le : 1 ≤ (d:ℝ)^2 * ((H:ℝ)/n) := by
    rw [← mul_div_assoc,le_div_iff₀ pn,one_mul]
    exact_mod_cast size
  simp only [test,point,sub_self,mul_zero,sub_zero,one_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith) _

theorem tail (p : 0 < H) (left : a+H ≤ i) (right : i ≤ n) (d b : ℕ) :
    |test n a H d b i| ≤ 2*(n:ℝ) := by
  have l : (a:ℝ)+H ≤ i := by exact_mod_cast left
  have r : (i:ℝ) ≤ n := by exact_mod_cast right
  have u : (1:ℝ) ≤ H := by exact_mod_cast p
  have pn : (0:ℝ) < n := by linarith [Nat.cast_nonneg (α:=ℝ) a]
  have low : -2 ≤ ((H:ℝ)-2*((i:ℝ)-a))/n := by
    rw [le_div_iff₀ pn]
    linarith [Nat.cast_nonneg (α:=ℝ) a]
  have high : ((H:ℝ)-2*((i:ℝ)-a))/n ≤ 0 := by
    rw [div_le_iff₀ pn]
    linarith
  have f : (point n a H i)^2 ≤ 1 := by unfold point; nlinarith
  have k : |1-2*((i:ℝ)-a)| ≤ 2*(n:ℝ) := by
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) a]
  have t := unit d f
  have e := pow_le_one₀ (sq_nonneg _) t (n:=b)
  rw [test,abs_mul,pow_mul,abs_of_nonneg (pow_nonneg (sq_nonneg (T d (point n a H i))) b)]
  exact (mul_le_of_le_one_right (abs_nonneg _) e).trans k

theorem floor_term (p : 0 < H) (size : n ≤ d^2*H) (pn : 0 < n) (right : i ≤ n)
    (bound : |c i| ≤ 1) (before : i < a → c i = 0)
    (one : c a = 1) (after : a < i → i < a+H → c i ≤ 0) (b : ℕ) :
    (if i=a then (2:ℝ)^(2*b) else 0) - 2*n ≤ (c i:ℝ)*test n a H d b i := by
  by_cases eq : i = a
  · subst i
    rw [if_pos rfl,one,Int.cast_one,one_mul]
    exact (sub_le_self _ (by positivity)).trans (peak pn size a b)
  rw [if_neg eq,zero_sub]
  by_cases early : i < a
  · rw [before early,Int.cast_zero,zero_mul]
    exact neg_nonpos.mpr (by positivity)
  by_cases late : i < a+H
  · have x : (a:ℝ)+1 ≤ i := by exact_mod_cast (by omega : a+1 ≤ i)
    have m : (c i:ℝ) ≤ 0 := by exact_mod_cast after (by omega) late
    apply (neg_nonpos.mpr (by positivity : 0 ≤ (2:ℝ)*n)).trans
    unfold test
    apply mul_nonneg_of_nonpos_of_nonpos m
    rw [pow_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg (sq_nonneg _) _)
  have f : |(c i:ℝ)| ≤ 1 := by exact_mod_cast bound
  have e := tail p (Nat.le_of_not_gt late) right d b
  apply (abs_le.mp ?_).1
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) f).trans e

def powerSum (n : ℕ) (c : ℕ → ℤ) (j : ℕ) :=
  ∑ i ∈ range (n+1), c i * (i:ℤ)^j

theorem witness (p : 0 < H) (size : n ≤ d^2*H) (pn : 0 < n) (fit : a ≤ n)
    (bound : ∀ i ≤ n, |c i| ≤ 1) (before : ∀ i < a, c i = 0)
    (one : c a = 1) (after : ∀ i, a < i → i < a+H → c i ≤ 0)
    (room : (n+1)*(2*n) < 2^(2*b)) :
    ∃ j ≤ 1 + d*(2*b), powerSum n c j ≠ 0 := by
  by_contra! h
  have zero := test_degree n a H d b (n+1) (fun i => (c i:ℝ)) (by
    intro j hj
    have u := h j hj
    unfold powerSum at u
    simpa using congrArg (fun k : ℤ => (k:ℝ)) u)
  have le : ∑ i ∈ range (n+1), ((if i=a then (2:ℝ)^(2*b) else 0) - 2*n) ≤
      ∑ i ∈ range (n+1), (c i:ℝ)*test n a H d b i := by
    apply sum_le_sum
    intro i hi
    have e := Nat.lt_succ_iff.mp (mem_range.mp hi)
    exact floor_term p size pn e (bound i e) (before i) one (after i) b
  rw [zero,sum_sub_distrib,sum_ite_eq',if_pos (mem_range.mpr (by omega)),
    sum_const,card_range,nsmul_eq_mul] at le
  have g : (↑(n+1:ℕ):ℝ)*(2*n) < (2:ℝ)^(2*b) := by exact_mod_cast room
  exact not_le_of_gt g (sub_nonpos.mp le)

end
end WordSeparation.Arithmetic.Moment
