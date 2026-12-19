import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.GCD.Basic

/-! Elementary common multiples and central binomial coefficients.
The induction on the column avoids any estimates for the distribution of primes. -/
namespace WordSeparation.Arithmetic
open Finset

def M : ℕ → ℕ
  | 0 => 1
  | n+1 => Nat.lcm (M n) (n+1)

theorem M_pos (n : ℕ) : 0 < M n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.lcm_pos ih (Nat.succ_pos n)

theorem M_spec {n x : ℕ} : M n ∣ x ↔ ∀ i, 0 < i → i ≤ n → i ∣ x := by
  induction n with
  | zero => simp [M]; omega
  | succ n ih =>
    constructor
    · intro h i p le
      rcases Nat.eq_or_lt_of_le le with rfl|lt
      · exact dvd_trans (Nat.dvd_lcm_right _ _) h
      · exact ih.mp (dvd_trans (Nat.dvd_lcm_left _ _) h) i p (by omega)
    · intro h
      exact Nat.lcm_dvd (ih.mpr fun i p l => h i p (by omega)) (h _ (by omega) le_rfl)

theorem divides_M {i n : ℕ} (p : 0 < i) (le : i ≤ n) : i ∣ M n :=
  M_spec.mp dvd_rfl i p le

theorem M_mono {i n : ℕ} (le : i ≤ n) : M i ≤ M n :=
  Nat.le_of_dvd (M_pos _) (M_spec.mpr (fun _ p a => divides_M p (a.trans le)))

/-- The factor n+1 times every entry in row n divides any common multiple
through n+1. The two consecutive entries in column t suffice for column t+1. -/
theorem weighted {n t x : ℕ} (h : ∀ i, 0 < i → i ≤ n+1 → i ∣ x) (le : t ≤ n) :
    (n+1) * n.choose t ∣ x := by
  induction t generalizing n with
  | zero => simpa using h _ (Nat.succ_pos n) le_rfl
  | succ t ih =>
    cases n with
    | zero => omega
    | succ a =>
      let v := (a+2) * (a+1).choose (t+1)
      have e : v*(t+1) = (a+2)*((a+1)*a.choose t) := by
        unfold v
        rw [Nat.mul_assoc,← Nat.succ_mul_choose_eq]
      have f : v*(t+1) = (a+1-t)*((a+2)*(a+1).choose t) := by
        rw [e,Nat.mul_comm (a+1),Nat.choose_mul_succ_eq]
        ac_rfl
      have u : v*(t+1) ∣ (a+2)*x := by
        rw [e]
        exact Nat.mul_dvd_mul_left _ (ih (n:=a) (fun i p l => h i p (by omega)) (by omega))
      have w : v*(t+1) ∣ (a+1-t)*x := by
        rw [f]
        exact Nat.mul_dvd_mul_left _ (ih (n:=a+1) h (by omega))
      have z := Nat.dvd_sub u w
      rw [← Nat.sub_mul,show a+2-(a+1-t)=t+1 by omega,Nat.mul_comm v] at z
      exact Nat.dvd_of_mul_dvd_mul_left (Nat.succ_pos t) z

theorem entry_dvd {n t : ℕ} (p : 0 < t) (le : t ≤ n) :
    n.choose t * t ∣ M n := by
  cases t with
  | zero => omega
  | succ t =>
    cases n with
    | zero => omega
    | succ n =>
      rw [← Nat.succ_mul_choose_eq]
      exact weighted (fun _ => divides_M) (by omega)

theorem choose_dvd {n t : ℕ} (le : t ≤ n) : n.choose t ∣ M n := by
  cases t with
  | zero => simp
  | succ t => exact dvd_trans (dvd_mul_right _ _) (entry_dvd (Nat.succ_pos _) le)

theorem M_lower (n : ℕ) : 2^n ≤ (n+1)*M n := by
  rw [← Nat.sum_range_choose]
  calc
    _ ≤ ∑ _i ∈ range (n+1), M n := by
      exact sum_le_sum (fun _ h => Nat.le_of_dvd (M_pos _) (choose_dvd
        (Nat.le_of_lt_succ (mem_range.mp h))))
    _ = _ := by simp

theorem doubling (j : ℕ) : M (2*j) ∣ (2*j).choose j * M j := by
  apply M_spec.mpr
  intro i p le
  by_cases small : i ≤ j
  · exact dvd_mul_of_dvd_right (divides_M p small) _
  have f := entry_dvd (n := j) (t := i-j) (by omega) (by omega)
  apply dvd_trans _ (Nat.mul_dvd_mul_left ((2*j).choose j) f)
  rw [← Nat.mul_assoc,← show (2*j).choose i * i.choose j =
    (2*j).choose j * j.choose (i-j) from by
      simpa only [show 2*j-j=j by omega] using Nat.choose_mul le (by omega : j ≤ i)]
  rw [Nat.mul_assoc]
  apply dvd_mul_of_dvd_right
  cases i with
  | zero => omega
  | succ a =>
    rw [← Nat.choose_mul_succ_eq]
    exact dvd_mul_left _ _

theorem dyadic (r : ℕ) : M (2^r) ≤ 2^(2*2^r) := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pow_succ']
    have p : 0 < 2 * 2^r := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    have q := Nat.choose_pos (by omega : 2^r ≤ 2*2^r)
    have h := Nat.le_of_dvd (Nat.mul_pos q (M_pos _)) (doubling (2^r))
    refine h.trans ((Nat.mul_le_mul (Nat.choose_le_two_pow _ _ p).le ih).trans ?_)
    rw [← pow_add,show 2*2^r+2*2^r=2*(2*2^r) by omega]

theorem M_upper (n : ℕ) : M n ≤ 2^(4*n) := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    let r := Nat.log 2 (n+1)
    have l : 2^r ≤ n+1 := Nat.pow_log_le_self _ (by omega)
    have h : n+1 ≤ 2^(r+1) := (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le
    refine (M_mono h).trans ((dyadic _).trans (Nat.pow_le_pow_right (by decide) ?_))
    rw [pow_succ]
    omega

end WordSeparation.Arithmetic
