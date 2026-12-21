import WSA.Journey.Parity
import WSA.Gap

/-! Fitting the literal construction into the binary threshold for every sufficiently large degree. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Journey

open Transport Filter

variable {q k m L : ℕ}

theorem one_step (hq : 12 ≤ q) : (8*q)*cost q ≤ stepCost q := by
  have t : 2064 ≤ 2^q := le_trans (show 2064 ≤ 2^12 by decide)
    (Nat.pow_le_pow_right (by decide) hq)
  calc
    _ ≤ (8*q)*(258*q^6) := Nat.mul_le_mul_left _ (cost_le (by omega))
    _ = 2064*q^7 := by ring
    _ ≤ (2^q)*(2^q)^7 := Nat.mul_le_mul t (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = _ := by rw [← pow_succ',stepCost,← pow_mul,Nat.mul_comm]

theorem total (hq : 12 ≤ q) (h : k ≤ q) (m : ℕ) : budget k q m ≤ tourCost q m := by
  have e : 3*m ≤ m*(8*q) := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have f : 3*m+7*k+1 ≤ (m+2)*(8*q) := by
    rw [Nat.add_mul]
    omega
  calc
    _ ≤ (m+2)*(8*q)*cost q := Nat.mul_le_mul_right _ f
    _ = (m+2)*((8*q)*cost q) := by rw [mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (one_step hq)

theorem direct (hq : 18 ≤ q) (big : q < mCount q)
    (many : 2^(q-1) ≤ mCount q-2) (len : dirLength q ≤ L) :
    ∃ v u, PairAt L v u ∧ d v u = q ∧ mCount q-1 ≤ p v u := by
  obtain ⟨E,_⟩ := witness hq le_rfl big
  have c := closed_table (q := q) (by omega)
  let A := E.first c (by omega) ∅ (by simp)
  have r := (table_rotor (by omega : 0 < q)).first c
  obtain ⟨Z⟩ := toggle A (by omega)
  have bound := Nat.mul_le_mul_left (2*(mCount q-2)^2+(mCount q-2)+1)
    (choiceCost_mono (mCount q) (mCount q-2) (total (by omega : 12 ≤ q) le_rfl (mCount q)))
  obtain ⟨v,u,g,h,t⟩ := Z.directed (Fintype.card_fin q).le r many (bound.trans len)
  exact ⟨v,u,g,h,by omega⟩

theorem pair (hk : 18 ≤ k) (big : k+2 < mCount k) (len : pairLength k ≤ L) :
    ∃ v u, PairAt L v u ∧ Shared (k+2) v u ∧ max (d v u) (d u v) ≤ k+2 ∧
      mCount k-1 ≤ min (p v u) (p u v) := by
  obtain ⟨E,_⟩ := witness hk (by omega) big
  obtain ⟨W⟩ := wiring (by omega : 12 ≤ k)
  let a : Fin (k+2) := ⟨k,by omega⟩
  let b : Fin (k+2) := ⟨k+1,by omega⟩
  let s : Fin (k+2) := ⟨11,by omega⟩
  have c := closed_table (q := k+2) (by omega)
  have pin : ∀ i ∈ ({a,b} : Set (Fin (k+2))), k ≤ i.val := by
    intro i hi
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi
    rcases hi with rfl|rfl <;> simp [a,b]
  let A := E.first c (by omega) {a,b} pin
  let J := Wiring.first (a := a) (b := b) (s := s) W c
  have r := (table_rotor (by omega : 0 < k+2)).first c
  obtain ⟨Z⟩ := toggle A (by omega)
  have bound := choiceCost_mono (mCount k) (mCount k-2)
    (total (by omega : 12 ≤ k+2) (by omega : k ≤ k+2) (mCount k))
  have small : 3*cost (k+2) ≤ stepCost (k+2) :=
    (Nat.mul_le_mul_right _ (by omega : 3 ≤ 8*(k+2))).trans (one_step (by omega))
  have high := Nat.mul_le_mul_left (expand (mCount k-2))
    (Nat.add_le_add (Nat.mul_le_mul_left 3 bound) (Nat.mul_le_mul_left 11 small))
  obtain ⟨v,u,g,h,t⟩ := both (Z.controls J) (Fintype.card_fin (k+2)).le r (high.trans len)
  exact ⟨v,u,g,h,h.budget,by omega⟩

theorem exact_threshold :
    ∀ᶠ q : ℕ in atTop, ∀ L : ℕ, Real.exp (25*(q:ℝ)*2^q) ≤ L → Attain q L := by
  filter_upwards [enough_masks,(sub_top 2).eventually enough_masks,eventually_ge_atTop 20]
    with q a b hq
  change 12 ≤ q-2 ∧ q-2+2 < mCount (q-2) ∧ _ at b
  obtain ⟨l,t,g⟩ := a
  intro L h
  have v : binaryLength q ≤ L := by exact_mod_cast (binary_exp q).trans h
  refine ⟨direct (by omega) (by omega) (by omega) ((dirLength_bound l).trans v),?_⟩
  have e : q-2+2 = q := by omega
  have r := pair (by omega : 18 ≤ q-2) b.2.1 (L := L)
    ((pairLength_bound b.1).trans (by rwa [e]))
  rw [e] at r
  exact r

end Journey

end
end WSA
