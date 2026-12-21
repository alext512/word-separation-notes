import WSA.Finite.Checks

/-! Directed separation even below the threshold for attaining the exact unrestricted cost. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace FiniteMask

theorem finite_budget {q L : ℕ} (size : 12 ≤ q) (many : q < mCount q)
    (len : dirLength q ≤ L) :
    ∃ v u, PairAt L v u ∧ d v u ≤ q ∧ mCount q-1 ≤ p v u := by
  obtain ⟨E⟩ := binary_eraser size le_rfl (by omega) many
  have c := closed_table (q := q) (by omega)
  let A := E.first c (by omega) ∅ (by simp)
  have r := (table_rotor (by omega : 0 < q)).first c
  let n := mCount q - 2
  obtain ⟨Z⟩ := A.toggle (n := n) (by unfold n; omega)
  let V := directed n Z.X Z.X
  let U := directed n Z.X Z.Y
  have a : Single _ V _ _ := ((Z.yes.repeat n).cat Z.yes).cat (Z.yes.repeat (2*n^2))
  have b : Dead _ U _ := ((Z.yes.repeat n).kill Z.no).cat _
  have bound : V.length ≤ L := by
    unfold V
    rw [len_directed]
    exact (Nat.mul_le_mul_left _ Z.len).trans len
  have ne : V ≠ U := by intro e; rw [e] at a; exact a.ne_dead b
  have bal := Z.bal.directed n
  have pair := bal.padAt ne bound
  have hard := (Z.equal.directed.pad bal L).lt pair.diff
  obtain ⟨f,hf⟩ := r.power (L-V.length)
  have small := (d_le (nfa_bound _ ((a.cat (hf _)).separate_dead
    (b.cat (List.replicate (L-U.length) false))))).trans (Fintype.card_fin q).le
  exact ⟨_,_,pair,small,(show mCount q-1 ≤ n+1 by unfold n; omega).trans hard⟩

theorem directed_costs (L : ℕ) (large : dirLength 14 ≤ L) :
    ∃ v u, PairAt L v u ∧ 11 ≤ d v u ∧ d v u ≤ 14 ∧ 1276 ≤ p v u := by
  obtain ⟨v,u,pair,upper,lower⟩ :=
    finite_budget (q := 14) (by decide) (by rw [fourteen.1]; decide) large
  rw [fourteen.1] at lower
  refine ⟨v,u,pair,?_,upper,lower⟩
  by_contra! h
  have a := (cost_chain pair.diff).2
  have : 1276 ≤ 2^10 := lower.trans (a.1.trans (a.2.trans
    (Nat.pow_le_pow_right (by decide) (by omega))))
  exact absurd this (by decide)

end FiniteMask

end
end WSA
