import WSA.Variation.Cycles
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-! The characteristic polynomial of a single rational cycle. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Factors

open Matrix Polynomial Function

variable {Q : Type} [Fintype Q] [DecidableEq Q] {g : Q → Q} {i j : Q} {d : ℕ}

def step (g : Q → Q) : Matrix Q Q ℚ := Matrix.of fun i j => if g i = j then 1 else 0

omit [Fintype Q] in
@[simp] theorem entry (g : Q → Q) (i j : Q) : step g i j = if g i = j then 1 else 0 := rfl

theorem power (g : Q → Q) (n : ℕ) (i j : Q) :
    (step g ^ n) i j = if g^[n] i = j then 1 else 0 := by
  induction n generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply,iterate_succ_apply]
    simp only [entry,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,mem_univ,if_true,ih]

theorem top (g : Q → Q) (h : Fintype.card Q = d) : (step g).charpoly.coeff d = 1 := by
  simpa only [charpoly_natDegree_eq_dim,h] using (step g).charpoly_monic.coeff_natDegree

theorem beneath (h : Fintype.card Q = d) (back : g^[d] i = i)
    (diff : ∀ a < d, ∀ b < d, g^[a] i = g^[b] i → a = b) {j : ℕ} (hj : j < d) :
    (step g).charpoly.coeff j = -(if j = 0 then 1 else 0) := by
  have E := congrArg (fun M : Matrix Q Q ℚ => M i (g^[j] i)) (aeval_self_charpoly (step g))
  dsimp only at E
  rw [aeval_eq_sum_range,charpoly_natDegree_eq_dim,h,Finset.sum_range_succ,Matrix.add_apply,
    Matrix.sum_apply,Matrix.zero_apply,Matrix.smul_apply,top g h,one_smul,power,back] at E
  rw [Finset.sum_eq_single_of_mem j (mem_range.mpr hj)] at E
  · have eq : i = g^[j] i ↔ j = 0 := by
      exact ⟨fun k => diff j hj 0 (Nat.zero_lt_of_lt hj) k.symm, by rintro rfl; rfl⟩
    rw [Matrix.smul_apply,power,if_pos rfl,smul_eq_mul,mul_one,if_congr eq rfl rfl] at E
    exact eq_neg_of_add_eq_zero_left E
  · intro a ha ne
    rw [Matrix.smul_apply,power,if_neg (fun e => ne (diff a (mem_range.mp ha) j hj e)),smul_zero]

theorem cycle (h : Fintype.card Q = d) (back : g^[d] i = i)
    (diff : ∀ a < d, ∀ b < d, g^[a] i = g^[b] i → a = b) :
    (step g).charpoly = X^d - 1 := by
  have hd : 0 < d := by rw [← h]; exact Fintype.card_pos_iff.mpr ⟨i⟩
  ext j
  rw [coeff_sub,coeff_X_pow,coeff_one]
  rcases lt_trichotomy j d with s|rfl|s
  · rw [beneath h back diff s,if_neg s.ne,zero_sub]
  · rw [top g h,if_pos rfl,if_neg hd.ne',sub_zero]
  · rw [coeff_eq_zero_of_natDegree_lt (by rwa [charpoly_natDegree_eq_dim,h]),
      if_neg s.ne',if_neg (hd.trans s).ne',sub_zero]

end Factors

end
end WSA
