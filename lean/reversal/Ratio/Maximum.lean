import Ratio.Consequences

/-! The maximum over ordinary deterministic costs and loss on dyadic degrees. -/
namespace WordSeparation.Ratio
open ReversalCore WordSeparation.Returns Real

noncomputable section

def ordinary (m k : ℕ) : Prop :=
  ∃ (u v : Word), u.length = m ∧ v.length = m ∧ u ≠ v ∧ IsD u v k

def possible (m : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range ((tapeCover m).size+1)).filter (ordinary m)

theorem mem_possible {m k : ℕ} : k ∈ possible m ↔ ordinary m k := by
  classical
  rw [possible,Finset.mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨_,_,a,b,c,h⟩
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (h.2 _ (dfa_finite a b c)))

def S (m : ℕ) : ℕ := by
  classical
  exact if p : (possible m).Nonempty then (possible m).max' p else 0

theorem S_spec {m : ℕ} (hm : 0 < m) :
    ordinary m (S m) ∧ ∀ k, ordinary m k → k ≤ S m := by
  classical
  obtain ⟨u,v,D,_,a,b,c,d,_,_⟩ := (H_spec hm).1
  have p : (possible m).Nonempty := ⟨D,mem_possible.mpr ⟨u,v,a,b,c,d⟩⟩
  rw [S,dif_pos p]
  exact ⟨mem_possible.mp (Finset.max'_mem _ _),
    fun _ e => Finset.le_max' _ _ (mem_possible.mpr e)⟩

theorem comparison {m L : ℕ} (hm : 0 < m) (hs : 3 ≤ S m)
    (room : (m:ℝ) * exp (601000*(log (S m))^2) ≤ L) :
    (1/124:ℝ) * S m / log (S m) ≤ H L := by
  obtain ⟨u,v,a,b,c,d⟩ := (S_spec hm).1
  exact compare_pair hs (a.trans b.symm) c d (by rwa [a])

def lengthCost (n : ℕ) := hS n * multiplier n

theorem dyadic_reader {k : ℕ} (hk : 7 ≤ k) :
    states (2^(2*k)) ≤ 2^k := by
  have f : 12*k+19 ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k h ih => rw [pow_succ]; omega
  have z : 2 ≤ 2^(2*k) :=
    Nat.le_trans (by decide : 2 ≤ 2^1) (Nat.pow_le_pow_right (by decide) (by omega))
  have a := coarse_states z
  have b := lg_le (le_refl (2^(2*k)))
  omega

/-- At the threshold for degree 2^(2k), even the integer part of H(L)
is at least 2^k. -/
theorem dyadic_cost {k L : ℕ} (hk : 7 ≤ k) (p : 0 < L)
    (room : lengthCost (2^(2*k)) ≤ L) :
    2^k ≤ (maximum L).1 / (maximum L).2 := by
  have h := maximum_spec p
  have z : 2 ≤ 2^(2*k) :=
    Nat.le_trans (by decide : 2 ≤ 2^1) (Nat.pow_le_pow_right (by decide) (by omega))
  have c := (general_ratio z room h).trans_le (Nat.mul_le_mul_left _ (dyadic_reader hk))
  rw [two_mul,pow_add,mul_assoc,Nat.mul_comm (maximum L).1] at c
  exact (Nat.le_div_iff_mul_le h.1.positive).mpr
    (Nat.le_of_mul_le_mul_left c.le (Nat.pow_pos (by decide)))

theorem dyadic_overhead (r : ℕ) : multiplier (2^r) ≤ 2^(r*(149040*r+2263)) := by
  have l := lg_le (le_refl (2^r))
  unfold multiplier
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

end
end WordSeparation.Ratio
