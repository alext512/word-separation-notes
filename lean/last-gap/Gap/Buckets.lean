import Arithmetic.Test
import Finite.Gap
import Mathlib.Data.Int.ModEq

/-! Recover a descriptor class from a power moment without assuming
primality. It suffices that equal labels force congruent times. -/
namespace WordSeparation.Gap
open GapCore WordSeparation.Arithmetic.Moment
open scoped Classical
variable {n j p e : ℕ} {c : ℕ → ℤ}

theorem size_moment (j : ℕ) (len : n+1 ≤ 2^e) (b : ∀ i ≤ n, |c i| ≤ 1) :
    (powerSum n c j).natAbs ≤ 2^(e*(j+1)) := by
  have le : |powerSum n c j| ≤ ((2:ℤ)^e)^j * 2^e := by
    unfold powerSum
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans (b:=∑ _i ∈ Finset.range (n+1), ((2:ℤ)^e)^j)
    · apply Finset.sum_le_sum
      intro i h
      have u := Finset.mem_range.mp h
      rw [abs_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ (i:ℤ))]
      apply (mul_le_of_le_one_left (by positivity) (b i (by omega))).trans
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : i ≤ 2^e)) _
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast len) (by positivity)
  rw [← pow_mul,← pow_add,← Nat.mul_succ,← Int.natCast_natAbs] at le
  exact_mod_cast le

theorem sign_room (len : 2*(n+1) ≤ 2^e) : (n+1)*(2*n) < 2^(2*(2*e)) := by
  apply lt_of_lt_of_le (b:=2^(e+e))
  · rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
  exact Nat.pow_le_pow_right (by decide) (by omega)

variable {α β : Type} {xs : List α} {P : α → Prop} {w : α → ℤ}

theorem reduce_power (xs : List α) (w : α → ℤ) (P : α → Prop)
    (time : α → ℕ) (p j : ℕ) :
    GapCore.score xs (fun x => w x * (time x:ℤ)^j) P ≡
      GapCore.score xs (fun x => w x * ((time x%p:ℕ):ℤ)^j) P [ZMOD p] := by
  induction xs with
  | nil => exact Int.ModEq.rfl
  | cons x xs ih =>
    rw [score_cons,score_cons]
    apply Int.ModEq.add _ ih
    split
    · have h : time x ≡ time x%p [MOD p] := (Nat.mod_mod _ _).symm
      exact ((Int.natCast_modEq_iff.mpr h).pow j).mul_left _
    exact Int.ModEq.rfl

theorem score_factor (v : α → ℤ) (k : ℤ)
    (fixed : ∀ x ∈ xs, P x → v x = k) :
    GapCore.score xs (fun x => w x * v x) P = GapCore.score xs w P * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [score_cons,score_cons,add_mul,ih (fun y m => fixed y (List.mem_cons_of_mem _ m))]
    by_cases h : P x
    · rw [if_pos h,if_pos h,fixed x List.mem_cons_self h]
    rw [if_neg h,if_neg h,zero_mul]

theorem bucket (time : α → ℕ) (label : α → β)
    (cong : ∀ x ∈ xs, P x → ∀ y ∈ xs, P y → label x = label y → time x%p = time y%p)
    (mark : ¬ p ∣ (GapCore.score xs (fun x => w x * (time x:ℤ)^j) P).natAbs) :
    ∃ x ∈ xs, P x ∧ GapCore.score xs w (fun y => P y ∧ label y = label x) ≠ 0 := by
  have diff : GapCore.score xs (fun x => w x * ((time x%p:ℕ):ℤ)^j) P ≠ 0 := by
    intro eq
    have div := reduce_power xs w P time p j
    rw [eq,Int.modEq_zero_iff_dvd] at div
    exact mark (by exact_mod_cast Int.natAbs_dvd_natAbs.mpr div)
  obtain ⟨x,hx,u,nz⟩ := nonzero_part label diff
  refine ⟨x,hx,u,fun no => nz ?_⟩
  have fixed (y) (m : y ∈ xs) (hy : P y ∧ label y = label x) :
      ((time y%p:ℕ):ℤ)^j = ((time x%p:ℕ):ℤ)^j := by rw [cong y m hy.1 x hx u hy.2]
  rw [score_factor _ _ fixed,no,zero_mul]

end WordSeparation.Gap
