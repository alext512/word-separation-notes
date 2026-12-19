import Gap.Assemble
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Find

/-! Balance by integer comparisons, avoiding any rounding assumptions.
The factor e⁵ in the state count contributes e¹⁹ after fourth powers. -/
namespace WordSeparation.Gap
open ReversalCore
open scoped Classical
noncomputable section

def depth (n : ℕ) := Nat.clog 2 (2*(n+1))

theorem depth_pos (n : ℕ) : 0 < depth n := Nat.clog_pos (by decide) (by omega)
theorem depth_size (n : ℕ) : 2*(n+1) ≤ 2^depth n := Nat.le_pow_clog (by decide) _

theorem depth_low (n : ℕ) : 2^(depth n-1) < 2*(n+1) :=
  Nat.pow_pred_clog_lt_self (by decide) (by omega)

theorem depth_upper (n : ℕ) : depth n ≤ n+1 := by
  apply (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp
  rw [pow_succ]
  have := Nat.lt_two_pow_self (n:=n)
  omega

theorem coarse (n : ℕ) : ∃ k : ℕ, n ≤ k^4*depth n := by
  refine ⟨n+1,?_⟩
  have a : n+1 ≤ (n+1)^4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos n) (by decide : 1 ≤ 4)
  have := Nat.mul_le_mul_left ((n+1)^4) (show 1 ≤ depth n from depth_pos n)
  omega

def block (n : ℕ) := Nat.find (coarse n)
def states (n : ℕ) := allowance (block n) (depth n)

theorem block_valid (n : ℕ) : n ≤ block n ^ 4 * depth n := Nat.find_spec (coarse n)

theorem block_pos {n : ℕ} (p : 0 < n) : 0 < block n := by
  have h := block_valid n
  by_contra! e
  simp [Nat.eq_zero_of_le_zero e] at h
  omega

theorem close (n : ℕ) : block n ^ 4 * depth n ≤ 16*n := by
  by_cases a : block n = 0
  · simp [a]
  have pn : 0 < n := by
    by_contra! h
    exact a (Nat.eq_zero_of_le_zero (Nat.find_min' (coarse n)
      (show n ≤ 0^4*depth n by omega)))
  by_cases b : block n = 1
  · simp only [b,one_pow,one_mul]
    have := depth_upper n
    omega
  have d := Nat.find_min (coarse n) (show block n-1 < block n by omega)
  have low : (block n-1)^4*depth n ≤ n := Nat.le_of_lt (lt_of_not_ge d)
  have up := Nat.pow_le_pow_left (show block n ≤ 2*(block n-1) by omega) 4
  apply (Nat.mul_le_mul_right (depth n) up).trans
  rw [mul_pow,mul_assoc]
  exact Nat.mul_le_mul_left 16 low

theorem integer (n : ℕ) :
    states n ^ 4 ≤ 66692160^4 * n * depth n ^ 19 := by
  unfold states allowance
  calc
    _ = 33346080^4 * (block n ^ 4 * depth n) * depth n ^ 19 := by ring
    _ ≤ 33346080^4 * (16*n) * depth n ^ 19 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (close n))
    _ = _ := by ring

theorem machines {n : ℕ} {x y : Bits} (a : x.length = n) (b : y.length = n) (d : x ≠ y) :
    DAtMost (states n) x y ∧ NAtMost (states n) x y := by
  have hn : 0 < n := by
    by_contra! h
    exact d ((List.eq_nil_of_length_eq_zero (by omega)).trans
      (List.eq_nil_of_length_eq_zero (by omega)).symm)
  have h : DAtMost (states n) x y :=
    finite_bound (block_pos hn) (depth_pos n) (by rw [a]; exact block_valid n)
      (by rw [a]; exact depth_size n) (a.trans b.symm) d
  exact ⟨h,deterministic h⟩

end
end WordSeparation.Gap
