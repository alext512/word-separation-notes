import WSA.Budget
import WSA.Density
import WSA.MaskWord
import WSA.Growth
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The uniform length theorem, with explicit lower bounds and extremal consequence. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

open Filter Topology
variable {q L n k : ℕ} {u v : Word}

theorem binary_exp (q : ℕ) :
    (binaryLength q : ℝ) ≤ Real.exp (25*(q:ℝ)*2^q) := by
  let m := 25*q*2^q
  have b : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  calc
    _ = (2:ℝ)^m := by simp [binaryLength,m]
    _ ≤ (Real.exp 1)^m := pow_le_pow_left₀ (by norm_num) b m
    _ = _ := by rw [← Real.exp_nat_mul]; simp [m]

theorem sub_top (a : ℕ) : Tendsto (fun q : ℕ => q-a) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b+a)] with q h
  omega

def Attain (q L : ℕ) : Prop :=
  (∃ v u, PairAt L v u ∧ d v u = q ∧ mCount q-1 ≤ p v u) ∧
  (∃ v u, PairAt L v u ∧ Shared q v u ∧ max (d v u) (d u v) ≤ q ∧
    mCount (q-2)-1 ≤ min (p v u) (p u v))

theorem all_binary_lengths :
    ∀ᶠ q : ℕ in atTop, ∀ L : ℕ, binaryLength q ≤ L → Attain q L := by
  filter_upwards [enough_masks,(sub_top 2).eventually enough_masks] with q a b
  change 12 ≤ q-2 ∧ q-2+2 < mCount (q-2) ∧ _ at b
  obtain ⟨hq,t,g⟩ := a
  intro L l
  refine ⟨finite_directed hq (by omega) (by omega) ((dirLength_bound hq).trans l),?_⟩
  have e : q-2+2 = q := by omega
  have r := finite_both b.1 b.2.1 (L := L)
    ((pairLength_bound b.1).trans (by rwa [e]))
  rw [e] at r
  exact r

/-- K = 25 is sufficient, with the same threshold for the two assertions. -/
theorem gap_explicit :
    ∀ᶠ q : ℕ in atTop, ∀ L : ℕ, Real.exp (25*(q:ℝ)*2^q) ≤ L → Attain q L := by
  filter_upwards [all_binary_lengths] with q h
  intro L l
  exact h L (by exact_mod_cast (binary_exp q).trans l)

theorem ambiguity_gap :
    ∃ K : ℝ, 0 < K ∧ ∃ q₀ : ℕ, ∀ q ≥ q₀, ∀ L : ℕ, Real.exp (K*q*2^q) ≤ L →
      (∃ v u, PairAt L v u ∧ d v u = q ∧ mCount q-1 ≤ p v u) ∧
      (∃ v u, PairAt L v u ∧ Shared q v u ∧ max (d v u) (d u v) ≤ q ∧
        mCount (q-2)-1 ≤ min (p v u) (p u v)) :=
  ⟨25,by norm_num,eventually_atTop.1 gap_explicit⟩

theorem uniform_gap {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ L : ℕ, Real.exp (25*(q:ℝ)*2^q) ≤ L →
      (∃ v u, PairAt L v u ∧ d v u = q ∧ (1-ε)*2^q ≤ (p v u : ℝ)) ∧
      (∃ v u, PairAt L v u ∧ Shared q v u ∧ max (d v u) (d u v) ≤ q ∧
        (1-ε)*2^(q-2) ≤ (min (p v u) (p u v) : ℝ)) := by
  have limit : ∀ᶠ k : ℕ in atTop, (1-ε) * 2^k ≤ ((mCount k-1 : ℕ) : ℝ) := by
    filter_upwards [lower_density.eventually (lt_mem_nhds (show 1-ε < 1 by linarith))]
      with k h
    exact ((lt_div_iff₀ (by positivity : 0 < (2:ℝ)^k)).mp h).le
  filter_upwards [gap_explicit,limit,(sub_top 2).eventually limit] with q g a b
  intro L l
  obtain ⟨⟨v,u,h,dv,pv⟩,⟨x,y,t,s,dx,px⟩⟩ := g L l
  exact ⟨⟨v,u,h,dv,a.trans (by exact_mod_cast pv)⟩,
    ⟨x,y,t,s,dx,b.trans (by exact_mod_cast px)⟩⟩

/-- The extra predicate permits either the balanced class or all distinct
pairs of a given length. -/
def priceSet (R : Word → Word → Prop) (q L : ℕ) : Set ℕ :=
  {z | ∃ v u, v.length = L ∧ u.length = L ∧ v ≠ u ∧ R v u ∧ d v u ≤ q ∧ p v u = z}

def maxPrice (R : Word → Word → Prop) (q L : ℕ) : ℕ := sSup (priceSet R q L)

theorem price_le {R : Word → Word → Prop} (h : n ∈ priceSet R q L) : n ≤ 2^q-1 := by
  obtain ⟨v,u,_,_,e,_,t,rfl⟩ := h
  exact (p_bound e).trans (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) t) _)

theorem Attain.maximum (g : Attain q L) {R : Word → Word → Prop}
    (wide : ∀ v u, PairAt L v u → R v u) :
    maxPrice R q L ∈ priceSet R q L ∧ mCount q-1 ≤ maxPrice R q L ∧ maxPrice R q L ≤ 2^q-1 := by
  obtain ⟨v,u,h,a,b⟩ := g.1
  have t : p v u ∈ priceSet R q L := ⟨v,u,h.left,h.right,h.diff,wide v u h,a.le,rfl⟩
  have bd : BddAbove (priceSet R q L) := ⟨_,fun _ r => price_le r⟩
  have mem := Nat.sSup_mem ⟨_,t⟩ bd
  exact ⟨mem,b.trans (le_csSup bd t),price_le mem⟩

theorem maximum_asymptotic (R : Word → Word → Prop) (wide : ∀ L v u, PairAt L v u → R v u)
    (len : ℕ → ℕ) (large : ∀ᶠ q : ℕ in atTop, Real.exp (25*(q:ℝ)*2^q) ≤ len q) :
    Tendsto (fun q : ℕ => (maxPrice R q (len q) : ℝ) / 2^q) atTop (𝓝 1) := by
  have m : ∀ᶠ q : ℕ in atTop,
      mCount q-1 ≤ maxPrice R q (len q) ∧ maxPrice R q (len q) ≤ 2^q := by
    filter_upwards [gap_explicit,large] with q g h
    obtain ⟨_,a,b⟩ := (g _ h).maximum (wide _)
    exact ⟨a,b.trans (Nat.sub_le _ _)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower_density tendsto_const_nhds ?_ ?_
  · filter_upwards [m] with q h
    exact div_le_div_of_nonneg_right (by exact_mod_cast h.1) (by positivity)
  · filter_upwards [m] with q h
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast h.2)

end
end WSA
