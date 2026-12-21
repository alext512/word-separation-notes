import WSA.Journey.Lengths
import WSA.Profile

/-! Uniform statement of Theorem 2 for the printed construction, including exponential witnesses. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Paper
open Real Filter Topology
variable {q L : ℕ} {u v : Word}

def loss (q : ℕ) := 1 - ((mCount q-1 : ℕ) : ℝ) / 2^q

def error (q : ℕ) := max (loss q) (loss (q-2))

theorem loss_tends : Tendsto loss atTop (𝓝 0) := by
  simpa only [sub_self] using (tendsto_const_nhds (x := (1:ℝ))).sub lower_density

theorem error_tends : Tendsto error atTop (𝓝 0) := by
  simpa only [max_self] using loss_tends.max (loss_tends.comp (sub_top 2))

theorem from_loss {ε : ℝ} (h : loss q ≤ ε) :
    (1-ε)*2^q ≤ ((mCount q-1 : ℕ) : ℝ) := by
  apply (le_div_iff₀ (by positivity)).mp
  unfold loss at h
  linarith

theorem gap {ε : ℝ} (a : Attain q L) (h : error q ≤ ε) :
    (∃ v u, PairAt L v u ∧ d v u = q ∧ (1-ε)*2^q ≤ (p v u : ℝ)) ∧
    (∃ v u, PairAt L v u ∧ Shared q v u ∧ max (d v u) (d u v) ≤ q ∧
      (1-ε)*2^(q-2) ≤ (min (p v u) (p u v) : ℝ)) := by
  obtain ⟨⟨v,u,g,l,m⟩,⟨x,y,b,c,r,s⟩⟩ := a
  obtain ⟨i,j⟩ := max_le_iff.mp h
  exact ⟨⟨v,u,g,l,(from_loss i).trans (by exact_mod_cast m)⟩,
    ⟨x,y,b,c,r,(from_loss j).trans (by exact_mod_cast s)⟩⟩

theorem two :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∃ q₀ : ℕ, ∀ q ≥ q₀, ∀ L : ℕ,
      Real.exp (K*q*2^q) ≤ L →
      (∃ v u, PairAt L v u ∧ d v u = q ∧ (1-ε)*2^q ≤ (p v u : ℝ)) ∧
      (∃ v u, PairAt L v u ∧ Shared q v u ∧ max (d v u) (d u v) ≤ q ∧
        (1-ε)*2^(q-2) ≤ (min (p v u) (p u v) : ℝ)) := by
  refine ⟨25,by norm_num,fun ε pos => eventually_atTop.1 ?_⟩
  filter_upwards [Journey.exact_threshold,error_tends.eventually (gt_mem_nhds pos)] with q a b
  exact fun L h => gap (a L h) (le_of_lt b)

theorem direction (a : d v u = q) (ne : v ≠ u) (k : q < p v u) :
    ∃ A : ReversalCore.NFA (Fin q), A.separates v u ∧ Exponential A := by
  have g : IsN v u q := a ▸ d_spec ne
  obtain ⟨n,l,B,h⟩ := g.1
  have e := le_antisymm l (g.2 n ⟨n,le_rfl,B,h⟩)
  subst n
  exact ⟨B,h,below_cost h (by rwa [Fintype.card_fin])⟩

theorem directions (a : Shared q v u) (k : q < min (p v u) (p u v)) :
    ∃ (Q : Type) (_ : Fintype Q), Fintype.card Q ≤ q ∧ ∃ (T : Tab Q) (x y z : Q),
      y ≠ z ∧ (point T x y).separates v u ∧ (point T x z).separates u v ∧
      Exponential (point T x y) ∧ Exponential (point T x z) := by
  obtain ⟨Q,t,l,T,x,y,z,n,pv,pu⟩ := a.witness
  have r := lt_min_iff.mp k
  exact ⟨Q,t,l,T,x,y,z,n,pv,pu,below_cost pv (l.trans_lt r.1),below_cost pu (l.trans_lt r.2)⟩

theorem large_power {n : ℕ} (h : 3 ≤ n) : n+3 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    rw [pow_succ]
    omega

/-- Exponential witnesses use the same test pairs as the uniform inequalities. -/
theorem witnesses :
    ∀ᶠ q : ℕ in atTop, ∀ L : ℕ, Real.exp (25*(q:ℝ)*2^q) ≤ L →
      (∃ v u, PairAt L v u ∧ d v u = q ∧ (1-error q)*2^q ≤ (p v u : ℝ) ∧
        ∃ A : ReversalCore.NFA (Fin q), A.separates v u ∧ Exponential A) ∧
      (∃ v u, PairAt L v u ∧ max (d v u) (d u v) ≤ q ∧
        (1-error q)*2^(q-2) ≤ (min (p v u) (p u v) : ℝ) ∧
        ∃ (Q : Type) (_ : Fintype Q), Fintype.card Q ≤ q ∧ ∃ (T : Tab Q) (x y z : Q),
          y ≠ z ∧ (point T x y).separates v u ∧ (point T x z).separates u v ∧
          Exponential (point T x y) ∧ Exponential (point T x z)) := by
  filter_upwards [Journey.exact_threshold,enough_masks,(sub_top 2).eventually enough_masks]
    with q a b c
  obtain ⟨hq,k,_⟩ := b
  change 12 ≤ q-2 ∧ q-2+2 < mCount (q-2) ∧ 2^(q-2-1)+2 ≤ mCount (q-2) at c
  have g := large_power (show 3 ≤ q-2-1 by omega)
  intro L h
  obtain ⟨⟨v,u,dv,e,pv⟩,⟨x,y,dw,s,r,px⟩⟩ := a L h
  refine ⟨⟨v,u,dv,e,?_,direction e dv.diff (by omega)⟩,
    ⟨x,y,dw,r,?_,directions s (by omega)⟩⟩
  · exact (from_loss (le_max_left _ _)).trans (by exact_mod_cast pv)
  · exact (from_loss (le_max_right _ _)).trans (by exact_mod_cast px)

end Paper

end
end WSA
