import WSA.MaskCount
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A quantitative estimate and the uniform density of the cuts. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

open Filter Topology

theorem omitted_fraction (k : ℕ) :
    (2:ℝ)^(k%6) * 63^(k/6) = 2^k * (63/64:ℝ)^(k/6) := by
  calc
    _ = (2:ℝ)^(k%6) * (2^6 * (63/64:ℝ))^(k/6) := by norm_num
    _ = _ := by
      rw [mul_pow,← pow_mul,← mul_assoc,← pow_add,Nat.mod_add_div]

/-- The two-sided weight exclusions can overlap when k is small. -/
theorem mask_lower (k : ℕ) :
    (2:ℝ)^k * (1-(63/64:ℝ)^(k/6)) - 2*∑ i ∈ Finset.range 6, (k.choose i : ℝ) ≤
      (mCount k : ℝ) := by
  have h : (2:ℝ)^k ≤ (mCount k : ℝ) + 2^(k%6) * 63^(k/6) +
      2*∑ i ∈ Finset.range 6, (k.choose i : ℝ) := by
    have z := mask_count k
    unfold tailSum at z
    exact_mod_cast z
  rw [omitted_fraction] at h
  linarith

theorem tail_bound {k : ℕ} (h : 1 ≤ k) : tailSum k ≤ 6*k^5 := by
  calc
    _ ≤ ∑ _ ∈ Finset.range 6, k^5 := by
      apply Finset.sum_le_sum
      intro i hi
      have g := Finset.mem_range.mp hi
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right h (by omega))
    _ = _ := by simp

theorem mask_upper (k : ℕ) : (mCount k : ℝ) ≤ 2^k := by exact_mod_cast mCount_le k

theorem loss_bound {k : ℕ} (h : 1 ≤ k) :
    1-(63/64:ℝ)^(k/6)-12*((k:ℝ)^5/2^k) ≤ (mCount k : ℝ) / 2^k := by
  have e : (2:ℝ)*∑ i ∈ Finset.range 6, (k.choose i : ℝ) ≤ 12*(k:ℝ)^5 := by
    have r := Nat.mul_le_mul_left 2 (tail_bound h)
    rw [← Nat.mul_assoc,show 2*6=12 by decide,tailSum] at r
    exact_mod_cast r
  have p := mask_lower k
  rw [le_div_iff₀ (by positivity : 0 < (2:ℝ)^k),sub_mul,mul_assoc,div_mul_cancel₀ _ (by positivity)]
  linarith

theorem mask_density :
    Tendsto (fun k : ℕ => (mCount k : ℝ) / 2^k) atTop (𝓝 1) := by
  have div : Tendsto (fun k : ℕ => k/6) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (6*b)] with k h
    omega
  have geom : Tendsto (fun k : ℕ => (63/64:ℝ)^(k/6)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 63/64)
      (by norm_num)).comp div
  have poly := tendsto_pow_const_div_const_pow_of_one_lt 5 (by norm_num : (1:ℝ)<2)
  have lim : Tendsto (fun k : ℕ => 1-(63/64:ℝ)^(k/6)-12*((k:ℝ)^5/2^k)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub geom).sub (poly.const_mul 12)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact loss_bound hk
  · exact Eventually.of_forall fun k => (div_le_one (by positivity)).mpr (mask_upper k)

theorem enough_masks :
    ∀ᶠ k : ℕ in atTop, 12 ≤ k ∧ k+2 < mCount k ∧ 2^(k-1)+2 ≤ mCount k := by
  filter_upwards [eventually_ge_atTop 12,mask_density.eventually
    (lt_mem_nhds (by norm_num : (3:ℝ)/4 < 1))] with k hk h
  have a : (3:ℝ) / 4 < mCount k / (2:ℝ)^k := h
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)] at a
  have z : 3*2^k < mCount k*4 := by exact_mod_cast a
  have e : 2^k = 2^(k-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have u : k-1 < 2^(k-1) := Nat.lt_two_pow_self
  omega

theorem lower_density :
    Tendsto (fun k : ℕ => ((mCount k-1 : ℕ) : ℝ) / 2^k) atTop (𝓝 1) := by
  have r : Tendsto (fun k : ℕ => (1:ℝ)/2^k) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ)<2)
  have g : Tendsto (fun k : ℕ => (mCount k : ℝ) / 2^k - 1/2^k) atTop (𝓝 1) := by
    simpa using mask_density.sub r
  apply g.congr'
  filter_upwards [enough_masks] with k hk
  have := hk.2.1
  rw [Nat.cast_sub (by omega : 1 ≤ mCount k),Nat.cast_one,sub_div]

end
end WSA
