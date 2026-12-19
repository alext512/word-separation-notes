import Ratio.Inversion

/-! The improved lower bound is realized by a balanced pair of the constructed
type at each sufficiently large length, in both NFA directions at once. -/
namespace WordSeparation.Ratio
open ReversalCore DFA.Revision Real

noncomputable section

def available (L : ℕ) : Finset ℕ := (Finset.range (integerRatio L+1)).filter
  (fun k => 7 ≤ k ∧ lengthCost (2^(2*k)) ≤ L)

def height (L : ℕ) : ℕ :=
  if h : (available L).Nonempty then 2^(Finset.max' (available L) h) else 0

theorem available_power {k L : ℕ} (hk : 7 ≤ k) (p : 0 < L)
    (room : lengthCost (2^(2*k)) ≤ L) : 2^k ≤ height L := by
  have fit : k < integerRatio L := lt_of_lt_of_le Nat.lt_two_pow_self (dyadic_cost hk p room)
  have a : k ∈ available L :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hk,room⟩
  have ne : (available L).Nonempty := ⟨_,a⟩
  rw [height,dif_pos ne]
  exact Nat.pow_le_pow_right (by decide) (Finset.le_max' _ _ a)

theorem height_witness {L : ℕ} (p : 0 < height L) :
    ∃ (u v : Word) (D R d e : ℕ), u ≠ v ∧ u.length = L ∧ v.length = L ∧
      (∀ a, u.count a = v.count a) ∧ IsD u v D ∧ IsD u.reverse v.reverse R ∧
      IsN u v d ∧ IsN v u e ∧ height L ^ 2 < D ∧ R ≤ height L ∧
      d ≤ height L ∧ e ≤ height L := by
  unfold height at p ⊢
  split at p <;> rename_i h
  · rw [dif_pos h]
    let k := (available L).max' h
    obtain ⟨_,hk,room⟩ := Finset.mem_filter.mp (Finset.max'_mem _ h)
    have z : 2 ≤ 2^(2*k) :=
      Nat.le_trans (by decide : 2 ≤ 2^1) (Nat.pow_le_pow_right (by decide)
        (by change 7 ≤ k at hk; omega))
    obtain ⟨u,v,w⟩ := WordSeparation.Returns.finite_transfer z room
    obtain ⟨D,d,R,a,b,c,f,g,l,_⟩ := w.costs
    obtain ⟨_,e,_,_,j,_,_,_,m,_⟩ := w.swap.costs
    refine ⟨u,v,D,R,d,e,w.distinct,w.left,w.right,w.counts,a,c,b,j,?_,
      g.trans (dyadic_reader hk),l.trans (dyadic_reader hk),m.trans (dyadic_reader hk)⟩
    rw [← pow_mul,Nat.mul_comm _ 2]
    exact f
  · omega

def BalancedStrong : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ L ≥ N, ∃ (u v : Word) (D R d e : ℕ),
    u ≠ v ∧ u.length = L ∧ v.length = L ∧ (∀ a, u.count a = v.count a) ∧
    IsD u v D ∧ IsD u.reverse v.reverse R ∧ IsN u v d ∧ IsN v u e ∧
    exp (c * (log L * log (log L))^(1/3:ℝ)) < (D:ℝ)/R ∧
    exp (c * (log L * log (log L))^(1/3:ℝ)) < (D:ℝ)/d ∧
    exp (c * (log L * log (log L))^(1/3:ℝ)) < (D:ℝ)/e

theorem balanced_of_short (h : Short hS) : BalancedStrong := by
  have h' : Inverted height := inverse (short_threshold h) available_power
  obtain ⟨c,pos,N,h⟩ := h'.real_bound
  refine ⟨c,pos,N,?_⟩
  intro L hL
  let x := exp (c * (log L * log (log L))^(1/3:ℝ))
  have small : x ≤ height L := h L hL
  have px : 0 < x := exp_pos _
  have g : 0 < height L := by exact_mod_cast px.trans_le small
  obtain ⟨u,v,D,R,d,e,a,b,c',z,A,C,F,G,t,m,n,r⟩ := height_witness g
  have cmp (q : ℕ) (p : 0 < q) (le : q ≤ height L) : x < (D:ℝ)/q := by
    rw [lt_div_iff₀ (by positivity)]
    apply lt_of_le_of_lt (mul_le_mul small (by exact_mod_cast le : (q:ℝ) ≤ height L)
      (by positivity) (by positivity))
    rw [← pow_two]
    exact_mod_cast t
  obtain ⟨reader,_⟩ := C.attained
  have pr : 0 < R := Nat.lt_of_le_of_lt (Nat.zero_le _) reader.start.isLt
  exact ⟨u,v,D,R,d,e,a,b,c',z,A,C,F,G,cmp _ pr m,cmp _ F.positive n,cmp _ G.positive r⟩

end
end WordSeparation.Ratio
