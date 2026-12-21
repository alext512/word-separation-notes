import WSA.Factors.Layer
import WSA.Factors.Permutation
import WSA.Factors.Remove
import WSA.Factors.Eisenstein
import WSA.Variation.Flag

/-! Rational characteristic-polynomial proof of the bound on exceptional layers. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Factors

open Matrix LinearMap Polynomial Cycles Function

variable {Q : Type} [Fintype Q] {f : Perm Q} {F : ℕ → Space Q}
  {t : ℕ} (inv : ∀ j, Invar (shiftOp f) (F j))

theorem global (h : PrimeCycles f t) :
    chi (shiftOp f) = (X-1)^(reps f).card *
      ∏ i ∈ moving f, cyclotomic (minimalPeriod f i) ℚ := by
  rw [← matrix (shiftOp f) (Pi.basisFun ℚ Q),toMatrix_eq_toMatrix']
  exact decomposition h

theorem flag (m : Monotone F) (n : ℕ) :
    chi (inside inv n) =
      chi (inside inv 0) * ∏ j ∈ Finset.range n, chi (layer inv j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [next inv m,ih,Finset.prod_range_succ,mul_assoc]

theorem whole (m : Monotone F) (z : F 0 = ⊥) (n : ℕ) :
    chi (shiftOp f) = (∏ j ∈ Finset.range n, chi (layer inv j)) * chi (outside inv n) := by
  haveI : Subsingleton (F 0) := by rw [z]; infer_instance
  haveI : IsEmpty (Fin (Module.finrank ℚ (F 0))) := by
    rw [Module.finrank_zero_of_subsingleton]; infer_instance
  have e : chi (inside inv 0) = 1 := Matrix.det_isEmpty
  rw [final inv n,flag inv m,e,one_mul]

theorem enough (m : Monotone F) (n k : ℕ) (s : Finset Q)
    (pr : ∀ i ∈ s, (minimalPeriod f i).Prime)
    (bound : chi (inside inv n) ∣ (X-1)^k * ∏ i ∈ s, cyclotomic (minimalPeriod f i) ℚ) :
    toll f F n ≤ s.card := by
  induction n generalizing s with
  | zero => simp [toll]
  | succ n ih =>
    rw [next inv m] at bound
    rw [toll_succ]
    by_cases h : Exceptional f F n
    · rw [if_pos h]
      obtain ⟨i,g,use⟩ := consume (fun i a => rational_prime _ (pr i a))
        bound (period inv n) (orderOf_pos f) ((exceptional inv n).mp h)
      have good := ih _ (fun i e => pr i (Finset.mem_of_mem_erase e)) use
      rw [Finset.card_erase_of_mem g] at good
      have := Finset.card_pos.mpr ⟨i,g⟩
      omega
    · rw [if_neg h,add_zero]
      exact ih s pr ((dvd_mul_right _ _).trans bound)

include inv in
theorem count (h : PrimeCycles f t) (m : Monotone F) (n : ℕ) : toll f F n ≤ t := by
  apply le_trans _ (moving_le h)
  apply enough inv m n (reps f).card
  · exact fun i e => h.1 i (mem_filter.mp e).2
  rw [← global h,final inv n]
  exact dvd_mul_right _ _

theorem variation {T : Tab Q} {r : Col Q} (h : PrimeCycles f t)
    (s : Spins T f) (p : Fixed f r) (n : ℕ) : toll f (varFlag T r) n ≤ t :=
  count (flag_shift s p) h (flag_mono T r) n

end Factors

end
end WSA
