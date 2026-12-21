import WSA.Variation.Powering
import WSA.Variation.FiniteIdentity
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The transfer in §8 with absolute constant 184. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

open Filter Topology Real

def sqrtScale (q : ℕ) := Real.sqrt ((q:ℝ) * log q)

def threshold (q : ℕ) := ⌈sqrtScale q⌉₊

variable {q b s t : ℕ}

theorem scale_estimates (hq : 2 ≤ q) (large : 1 ≤ log q) :
    1 ≤ sqrtScale q ∧ log q ≤ sqrtScale q ∧ q ≤ threshold q ^ 2 ∧
    (threshold q : ℝ) ≤ 2*sqrtScale q ∧
    ((q / threshold q : ℕ) : ℝ)*log q ≤ sqrtScale q := by
  let H := sqrtScale q
  let d := threshold q
  have p : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have a : 0 ≤ log q := by linarith
  have m : log q ≤ (q:ℝ) := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < (q:ℝ))]
  have e : H^2 = (q:ℝ)*log q := Real.sq_sqrt (by positivity)
  have pos : 0 ≤ H := Real.sqrt_nonneg _
  have g : log q ≤ H := by nlinarith [mul_le_mul_of_nonneg_right m a]
  have low : 1 ≤ H := large.trans g
  have l : H ≤ (d:ℝ) := Nat.le_ceil _
  have u : (d:ℝ) < H+1 := Nat.ceil_lt_add_one (by linarith)
  refine ⟨low,g,?_,by change (d:ℝ) ≤ 2*H; linarith,?_⟩
  · have z : (q:ℝ) ≤ (d:ℝ)^2 := by nlinarith [le_mul_of_one_le_right (Nat.cast_nonneg q) large]
    exact_mod_cast z
  · let t := q/d
    have z : (t:ℝ)*d ≤ q := by exact_mod_cast Nat.div_mul_le_self q d
    have r : (t:ℝ)*H ≤ q := le_trans (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg _)) z
    apply le_of_mul_le_mul_right _ (show 0 < H by linarith)
    change t * log q * H ≤ H*H
    nlinarith [mul_le_mul_of_nonneg_right r a]

theorem length_exp (hq : 2 ≤ q) (large : 1 ≤ log q) :
    (identityLength q (q / threshold q) (Cutoff.power q (threshold q)) : ℝ) ≤
      (hT q : ℝ) * Real.exp (184*sqrtScale q) := by
  obtain ⟨z,g,b,u,t⟩ := scale_estimates hq large
  let d := threshold q
  have dp : 1 ≤ d := by
    have h : (1:ℝ) ≤ d := z.trans (Nat.le_ceil _)
    exact_mod_cast h
  have a : (Cutoff.power q d : ℝ) ≤ Real.exp (52*sqrtScale q) := by
    calc
      _ ≤ (2:ℝ)^(26*d) := by exact_mod_cast Cutoff.power_le dp b
      _ ≤ (Real.exp 1)^(26*d) := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (1:ℝ)]) _
      _ ≤ Real.exp (52*sqrtScale q) := by
        rw [← Real.exp_nat_mul,Real.exp_le_exp]
        push_cast
        unfold d
        linarith
  have r : (q:ℝ)^(66*(q/d+1)) ≤ Real.exp (132*sqrtScale q) := by
    rw [← Real.log_le_iff_le_exp (by positivity : 0 < (q:ℝ)^(66*(q/d+1))),Real.log_pow]
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    unfold d
    nlinarith
  unfold identityLength
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (mul_le_mul a r (by positivity) (Real.exp_pos _).le).trans (by
    rw [← Real.exp_add,show 52*sqrtScale q+132*sqrtScale q = 184*sqrtScale q by ring])

def BoundThrough (q : ℕ) (H : ℝ) :=
  ∃ x y, Balanced x y ∧ x ≠ y ∧ (x.length : ℝ) ≤ H ∧ PolyEq q x y

theorem identity_explicit (hq : 2 ≤ q) (large : 1 ≤ log q) :
    BoundThrough q ((hT q : ℝ)*Real.exp (184*sqrtScale q)) := by
  obtain ⟨z,_,b,_,_⟩ := scale_estimates hq large
  have dp : 1 ≤ threshold q := by exact_mod_cast (z.trans (Nat.le_ceil (sqrtScale q)))
  obtain ⟨x,y,a,d,k,g⟩ := finite_identity hq (Nat.div_le_self q (threshold q))
    (Cutoff.power_ge q (threshold q)) (cutoff_flattens dp b)
  exact ⟨x,y,a,d,(Nat.cast_le.mpr k).trans (length_exp hq large),g⟩

theorem identity_bound :
    ∀ᶠ q : ℕ in atTop, ∃ x y, Balanced x y ∧ x ≠ y ∧
      (x.length : ℝ) ≤ (hT q : ℝ)*Real.exp (184*Real.sqrt ((q:ℝ)*log q)) ∧ PolyEq q x y := by
  have top : Tendsto (fun q : ℕ => log q) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,top.eventually (eventually_ge_atTop 1)] with q h a
  exact identity_explicit h a

end
end WSA
