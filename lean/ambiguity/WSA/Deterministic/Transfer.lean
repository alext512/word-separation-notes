import WSA.Deterministic.Opposite
import WSA.Variation.Inversion

/-! Transfer from positive permutation identities by reversing the restricted actions. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

open Filter Topology Real
variable {q t s : ℕ}

theorem one_perm_rotation (hq : 2 ≤ q) (ht : t ≤ q) :
    ∃ x y, Balanced x y ∧ x ≠ y ∧ x.length ≤ hS q * q^(56*(t+1)) ∧ CoRotor q t x y := by
  obtain ⟨w,_,b,r⟩ := simultaneous_restriction hq ht
  obtain ⟨u,v,p,g⟩ := balanced_hS q
  have a := p.toBalanced.front w
  refine ⟨_,_,a.forward q,forward_ne (fun e => p.diff (front_injective w e)) q,?_,
    co_identity r g⟩
  rw [len_forward q a.len,front_len,p.left]
  have h : PowerBound q w.length (46*(t+1)) := b
  have v := PowerBound.two hq
  have cost := (expand_bound hq).mul ((v.mul (h.inc hq)).add
    (h.raiseBy hq (by omega)) hq)
  calc
    _ ≤ expand q * (2*hS q*(w.length+1) + hS q*w.length) := Nat.mul_le_mul_left _
      (Nat.add_le_add le_rfl (Nat.le_mul_of_pos_left _ (hS_pos _)))
    _ = hS q * (expand q * (2*(w.length+1)+w.length)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (cost.raiseBy hq (by omega))

theorem transfer_finite (hq : 2 ≤ q) (ht : t ≤ q) (l : q ≤ s) (flat : Flattens q t s) :
    hT q ≤ hS q * (s * q^(66*(t+1))) := by
  obtain ⟨u,v,a,d,b,g⟩ := one_perm_rotation hq ht
  have ne : (spaceWord s u).reverse ≠ (spaceWord s v).reverse := by
    intro e
    have z := congrArg List.reverse e
    rw [List.reverse_reverse,List.reverse_reverse] at z
    exact d (space_injective (by omega : 0 < s) z)
  have bd := hT_le (q := q) (k := (spaceWord s u).length)
    ⟨_,_,List.length_reverse,(List.length_reverse.trans (a.space s).len.symm),ne,
      g.reverse flat l⟩
  let H := hS q * q^(56*(t+1))
  have p : 0 < H := Nat.mul_pos (hS_pos _) (pow_pos (by omega) _)
  have z : (spaceWord s u).length ≤ 5*H*s := by
    refine (space_le s u).trans ((Nat.add_le_add (Nat.add_le_add le_rfl
      (Nat.mul_le_mul_right _ b)) le_rfl).trans ?_)
    change s + H*(2*s+1)+s ≤ 5*H*s
    nlinarith [Nat.le_mul_of_pos_left s p,Nat.le_mul_of_pos_right H (by omega : 0 < s)]
  have f : PowerBound q 5 3 := by
    exact (by decide : 5 ≤ 2^3).trans (Nat.pow_le_pow_left hq 3)
  have cost : PowerBound q (5*q^(56*(t+1))) (66*(t+1)) :=
    (f.mul (show PowerBound q (q^(56*(t+1))) (56*(t+1)) from Nat.le_refl _)).raiseBy
      hq (by omega)
  calc
    _ ≤ 5*H*s := bd.trans z
    _ = hS q * (s * (5*q^(56*(t+1)))) := by unfold H; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cost)

theorem permutation_transfer (hq : 2 ≤ q) (large : 1 ≤ log q) :
    (hT q : ℝ) ≤ hS q * Real.exp (184*sqrtScale q) := by
  obtain ⟨z,_,b,_,_⟩ := scale_estimates hq large
  let d := threshold q
  have dp : 1 ≤ d := by exact_mod_cast (z.trans (Nat.le_ceil (sqrtScale q)))
  have a := transfer_finite hq (Nat.div_le_self q d) (Cutoff.power_ge q d)
    (cutoff_flattens dp b)
  refine (Nat.cast_le.mpr a).trans ?_
  rw [Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < hT q by exact_mod_cast hT_pos q)
  rw [← Nat.cast_mul,← mul_assoc]
  exact length_exp hq large

def PermutationEstimate :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop, log (hS q) ≤ C * sqrtScale q

theorem estimate_iff : DeterministicEstimate ↔ PermutationEstimate := by
  constructor
  · rintro ⟨C,c,h⟩
    refine ⟨C,c,?_⟩
    filter_upwards [h] with q r
    exact (Real.log_le_log (by exact_mod_cast hS_pos q) (by exact_mod_cast hS_le_hT q)).trans r
  · rintro ⟨C,c,h⟩
    refine ⟨C+184,by linarith,?_⟩
    filter_upwards [h,eventually_ge_atTop 2,log_nat_top.eventually (eventually_ge_atTop 1)]
      with q r hq l
    apply (Real.log_le_iff_le_exp (by exact_mod_cast hT_pos q)).mpr
    rw [add_mul,Real.exp_add]
    exact (permutation_transfer hq l).trans (mul_le_mul_of_nonneg_right
      ((Real.log_le_iff_le_exp (by exact_mod_cast hS_pos q)).mp r) (Real.exp_pos _).le)

theorem square_lower_of_perm (h : PermutationEstimate) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ L ≥ N, ∃ v u,
      PairAt L v u ∧ c*(log L)^2/log (log L) ≤ (min (p v u) (p u v) : ℝ) :=
  square_lower_of_estimate (estimate_iff.mpr h)

end
end WSA
