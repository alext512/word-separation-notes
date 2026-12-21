import WSA.Finite.Connected
import WSA.Variation.Cycles

/-! Prime cycles and the common three-cycle budget for the explicit family. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Sample.Test

open Finset Function Cycles

variable {D : Test} {l : List ℕ}

def periods : List ℕ := [2,3,5,7]

theorem period_prime {p : ℕ} (a : p ∈ periods) : p.Prime := by
  simp [periods] at a
  rcases a with rfl|rfl|rfl|rfl <;> decide

def rotation (D : Test) : Bool := decide (0 < D.n) && every D.n fun i =>
  (anyAt D.n fun j => image (2^i) D.p == 2^j) &&
    periods.any (fun p => decide (D.n ≤ 3*p) && roll (2^i) D.p p == 2^i)

theorem action (g : D.rotation = true) :
    ∃ f : Fin D.n → Fin D.n,
      (∀ i, image (2^i.val) D.p = 2^(f i).val) ∧
      ∀ i, ∃ p : ℕ, p.Prime ∧ D.n ≤ 3*p ∧ f^[p] i = i := by
  simp only [rotation,Bool.and_eq_true,decide_eq_true_eq,every_true,any_true,beq_iff_eq,
    List.any_eq_true] at g
  choose f h using fun i => (g.2 i).1
  refine ⟨f,h,fun i => ?_⟩
  have t (k : ℕ) : roll (2^i.val) D.p k = 2^(f^[k] i).val := by
    induction k with
    | zero => rfl
    | succ k ih => rw [roll,ih,iterate_succ_apply',h]
  obtain ⟨p,m,u,x⟩ := (g.2 i).2
  rw [t] at x
  exact ⟨p,period_prime m,u,Fin.ext (Nat.pow_right_injective (by decide : 1 < 2) x)⟩

theorem three {Q : Type} [Fintype Q] {n : ℕ} (a : 0 < n) (f : Perm Q)
    (size : Fintype.card Q = n)
    (h : ∀ i, f i ≠ i → (minimalPeriod f i).Prime ∧ n ≤ 3 * minimalPeriod f i) :
    PrimeCycles f 3 := by
  refine ⟨fun i x => (h i x).1,moving f,?_,?_⟩
  · have u := Cycles.partition univ f (fun _ _ _ _ => mem_univ _)
    rw [card_univ,size] at u
    have e : ∑ i ∈ moving f, minimalPeriod f i ≤ n :=
      (sum_le_sum_of_subset (show moving f ⊆ reps f from filter_subset _ _)).trans_eq u
    have p : ∑ _ ∈ moving f, n ≤ ∑ i ∈ moving f, 3 * minimalPeriod f i :=
      sum_le_sum fun i m => (h i (mem_filter.mp m).2).2
    rw [sum_const,smul_eq_mul,← Finset.mul_sum] at p
    exact Nat.le_of_mul_le_mul_right (p.trans (Nat.mul_le_mul_left 3 e)) a
  · intro i e
    refine ⟨leader f i,mem_filter.mpr ⟨mem_reps.mpr (leader_id _ _),?_⟩,
      (orbit_comm _ _ _).mpr (leader_mem f i)⟩
    intro t
    have m := period_eq (leader_mem f i)
    exact e (minimalPeriod_eq_one_iff_isFixedPt.mp
      (m.symm.trans (minimalPeriod_eq_one_iff_isFixedPt.mpr t)))

theorem rotor (a : D.Sizes) (g : D.rotation = true) : RotorClass D.table 3 := by
  obtain ⟨f,h,s⟩ := action g
  have u : Surjective f := by
    intro i
    obtain ⟨p,m,_,e⟩ := s i
    cases p with
    | zero => exact (m.ne_zero rfl).elim
    | succ k => exact ⟨f^[k] i,by rwa [iterate_succ_apply'] at e⟩
  let z := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨u,rfl⟩)
  rw [rotation,Bool.and_eq_true,decide_eq_true_eq] at g
  refine ⟨z,?_,three g.1 z (Fintype.card_fin _) (fun i r => ?_)⟩
  · intro i j
    rw [← path_bit D.table false,← point a,lift_bit]
    change bit (image (2^i.val) D.p) j.val ↔ f i = j
    rw [h,bit_atom,Fin.ext_iff]
  · obtain ⟨p,m,x,v⟩ := s i
    letI : Fact p.Prime := ⟨m⟩
    have e : IsPeriodicPt z p i := v
    rw [minimalPeriod_eq_prime e r]
    exact ⟨m,x⟩

end Sample.Test

end
end WSA
