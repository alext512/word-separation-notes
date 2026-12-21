import WSA.Mean.Encoding
import WSA.Variation.Price
import WSA.Variation.ScaleLimit

/-! Equation (4) via the exact trial law and the prime power product. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Mean

open Filter Real

variable {q : ℕ}

theorem finite_transfer (hq : 4 ≤ q) (large : 1 ≤ log q) :
    BoundThrough q ((hT q : ℝ) * Real.exp (92*sqrtScale q)) := by
  let b := threshold q
  let s := PrimePower.power q b
  let t := q/b
  have two : 2 ≤ q := by omega
  obtain ⟨_,l,c,_,g⟩ := scale_estimates two large
  have hb : 2 ≤ b := by change q ≤ b^2 at c; nlinarith
  have hs : q ≤ s := (PrimePower.minimal q b).1
  obtain ⟨x,y,a,d,k,v⟩ := both_encodings two hs (PrimePower.flattens hb c)
  refine ⟨x,y,a,d,(Nat.cast_le.mpr k).trans ?_,v⟩
  have p : (0:ℝ) < q := by positivity
  have w : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_mul w.ne' (pow_pos p _).ne',Real.log_pow]
  push_cast
  change log s + (36+4*(t:ℝ)) * log q ≤ _
  change (t:ℝ) * log q ≤ _ at g
  have z : log s ≤ 52*sqrtScale q := PrimePower.total_log hq large
  linarith

theorem transfer :
    ∀ᶠ q : ℕ in atTop, BoundThrough q ((hT q : ℝ) * Real.exp (92*sqrtScale q)) := by
  filter_upwards [eventually_ge_atTop 4,log_nat_top.eventually (eventually_ge_atTop 1)] with q h a
  exact finite_transfer h a

theorem identity (h : DeterministicEstimate) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ q : ℕ in atTop, BoundThrough q (Real.exp (A * sqrtScale q)) := by
  obtain ⟨C,c,h⟩ := h
  refine ⟨C+92,by linarith,?_⟩
  filter_upwards [transfer,h] with q r b
  obtain ⟨x,y,a,d,k,g⟩ := r
  refine ⟨x,y,a,d,k.trans ?_,g⟩
  rw [add_mul,Real.exp_add]
  exact mul_le_mul_of_nonneg_right ((Real.log_le_iff_le_exp
    (by exact_mod_cast hT_pos q)).mp b) (Real.exp_pos _).le

theorem floor_cost {A c : ℝ} (a : 1 ≤ A) (pos : 0 < c) (small : 2*c*A^2 < 1) :
    ∀ᶠ L : ℕ in atTop, Real.exp (A * sqrtScale ⌊Length.index c L⌋₊) ≤ L := by
  have p : 0 < A := by linarith
  have k : √(2*c) < 1/A := by
    apply (Real.sqrt_lt (by positivity) (by positivity)).mpr
    rw [div_pow,one_pow,lt_div_iff₀ (by positivity)]
    exact small
  filter_upwards [(Length.floor_limit pos).eventually (gt_mem_nhds k),
      log_nat_top.eventually (eventually_gt_atTop 0),eventually_ge_atTop 1] with L u v w
  have l : 0 < log L := v
  apply (Real.le_log_iff_exp_le (show (0:ℝ) < L by exact_mod_cast w)).mp
  have z : sqrtScale ⌊Length.index c L⌋₊ / log L < 1/A := u
  rw [div_lt_div_iff₀ l p,one_mul,mul_comm] at z
  exact z.le

theorem floor_bound (h : DeterministicEstimate) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℕ in atTop, ∃ v u,
      PairAt L v u ∧ PolyEq ⌊Length.index c L⌋₊ v u ∧
      c * (log L)^2 / log (log L) < (min (p v u) (p u v) : ℝ) := by
  obtain ⟨A,a,b⟩ := identity h
  have ap : 0 < A := by linarith
  let c := 1/(8*A^2)
  have pos : 0 < c := by unfold c; positivity
  have small : 2*c*A^2 < 1 := by
    unfold c
    rw [← mul_div_assoc,mul_one,div_mul_eq_mul_div,div_lt_one (by positivity)]
    nlinarith [sq_pos_of_pos ap]
  refine ⟨c,pos,?_⟩
  filter_upwards [floor_cost a pos small,
    (tendsto_nat_floor_atTop.comp (Length.index_top pos)).eventually b] with L k g
  obtain ⟨x,y,z,m,l⟩ := BoundThrough.pad g k
  refine ⟨x,y,z,m,?_⟩
  have v : ⌊Length.index c L⌋₊ + 1 ≤ min (p x y) (p y x) := l
  exact (Nat.lt_floor_add_one (Length.index c L)).trans_le (by exact_mod_cast v)

end Mean

end
end WSA
