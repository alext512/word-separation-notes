import WSA.Journey.Threshold
import WSA.Inverse

/-! Length bounds expressed directly in the number of cuts and the logarithmic example of V1 §16. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Journey

open Transport Filter

variable {q k m n : ℕ}

theorem polynomial_traversal (h : k ≤ q) (size : 1 ≤ q) (l : q < m) :
    budget k q m ≤ 2838*m^7 := by
  have a : 3*m+7*k+1 ≤ 11*m := by omega
  have b : cost q ≤ 258*m^6 := (cost_le size).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l.le _))
  calc
    _ ≤ 11*m*(258*m^6) := Nat.mul_le_mul a b
    _ = _ := by ring

theorem binary_masks (hk : 4 ≤ k) (s : q ≤ k+2) (l : 2^(k-1) ≤ m) :
    binaryLength q ≤ m^(400*m) := by
  have e : 2^q ≤ 8*m := by
    calc
      _ ≤ 2^(3+(k-1)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 8*2^(k-1) := by rw [pow_add,show (2:ℕ)^3 = 8 by decide]
      _ ≤ _ := Nat.mul_le_mul_left _ l
  have j : 25*q*2^q ≤ (k-1)*(400*m) := by
    calc
      _ ≤ 25*(2*(k-1))*(8*m) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) e
      _ = _ := by ring
  calc
    _ ≤ 2^((k-1)*(400*m)) := Nat.pow_le_pow_right (by decide) j
    _ = (2^(k-1))^(400*m) := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left l _

theorem log_cost (hk : 4 ≤ k) (s : q ≤ k+2) (l : 2^(k-1) ≤ m) (t : n ≤ binaryLength q) :
    Real.log n ≤ 400*m*Real.log m := by
  by_cases a : n = 0
  · rw [a,Nat.cast_zero,Real.log_zero]
    have x : (1:ℝ) ≤ m := by exact_mod_cast (Nat.one_le_two_pow (n := k-1)).trans l
    exact mul_nonneg (by positivity) (Real.log_nonneg x)
  have e := t.trans (binary_masks hk s l)
  have p := Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero a) : (0:ℝ) < n)
    (show (n:ℝ) ≤ (m:ℝ)^(400*m) by exact_mod_cast e)
  rw [Real.log_pow] at p
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using p

theorem bounds :
    ∀ᶠ k : ℕ in atTop,
      (∀ q : ℕ, k ≤ q → q ≤ k+2 → budget k q (mCount k) ≤ 2838*(mCount k)^7) ∧
      Real.log (dirLength k) ≤ 400*mCount k*Real.log (mCount k) ∧
      Real.log (pairLength k) ≤ 400*mCount k*Real.log (mCount k) := by
  filter_upwards [enough_masks] with k a
  obtain ⟨hk,b,c⟩ := a
  exact ⟨fun _ h s => polynomial_traversal h (by omega) (by omega),
    log_cost (by omega : 4 ≤ k) (by omega) (by omega) (dirLength_bound hk),
    log_cost (by omega : 4 ≤ k) le_rfl (by omega) (pairLength_bound hk)⟩

theorem example_count :
    ∀ᶠ n : ℕ in atTop, let k := ⌈Real.logb 2 n⌉₊+1
                       n ≤ mCount k-2 ∧ mCount k ≤ 4*n := by
  have top : Tendsto (fun n : ℕ => Nat.clog 2 n + 1) atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [clog_top.eventually (eventually_ge_atTop m)] with n h
    exact h.trans (Nat.le_succ _)
  filter_upwards [eventually_ge_atTop 2,top.eventually enough_masks] with n hn a
  rw [ceiling_bits]
  have low : 2^(Nat.clog 2 n)+2 ≤ mCount (Nat.clog 2 n+1) := by simpa using a.2.2
  have h := Nat.le_pow_clog (by decide : 1<2) n
  have t := Nat.pow_pred_clog_lt_self (by decide : 1<2) (x := n) hn
  have p := Nat.clog_pos (by decide : 1<2) hn
  have u := mCount_le (Nat.clog 2 n+1)
  have e : Nat.clog 2 n+1 = (Nat.clog 2 n).pred+2 := by
    exact congrArg Nat.succ (Nat.succ_pred_eq_of_pos p).symm
  conv at u => rhs; rw [e,pow_add]
  exact ⟨by omega,by omega⟩

end Journey

end
end WSA
