import WSA.Moment.Uniform

/-! Orthogonality and the weighted Cauchy bound. No support condition on the witness. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Moment

open Function
variable {q p r : ℕ} {S : Finset ℕ} {F : ℕ → ℕ → ℝ} {f : ℕ → ℝ}

/-- The extra frequency one carries the constant. -/
structure Spectrum (q : ℕ) (S : Finset ℕ) (F : ℕ → ℕ → ℝ) (f : ℕ → ℝ) : Prop where
  constant : 1 ∈ S
  prime : ∀ p ∈ S, p ≠ 1 → p.Prime
  size : ∀ p ∈ S, p ≤ q
  budget : ∑ p ∈ S, p ≤ q+1
  period : ∀ p ∈ S, Periodic (F p) p
  centered : ∀ p ∈ S, p ≠ 1 → mean q (F p) = 0
  expand : ∀ i, f i = ∑ p ∈ S, F p i

namespace Spectrum
variable (h : Spectrum q S F f)

include h in
theorem pos (m : p ∈ S) : 0 < p := by
  by_cases a : p = 1
  · omega
  · exact (h.prime p m a).pos

include h in
theorem mixed (m : p ∈ S) (n : r ∈ S) (e : p ≠ r) :
    mean q (fun i => F p i * F r i) = 0 := by
  have cp : p.Coprime r := by
    by_cases u : p = 1
    · simp [u]
    by_cases v : r = 1
    · simp [v]
    exact (Nat.coprime_primes (h.prime p m u) (h.prime r n v)).mpr e
  have l : p*r ≤ q^2 := by rw [sq]; exact Nat.mul_le_mul (h.size p m) (h.size r n)
  rw [independent (h.pos m) (h.pos n) cp l (h.period p m) (h.period r n)]
  by_cases u : p = 1
  · rw [h.centered r n (by omega),mul_zero]
  · rw [h.centered p m u,zero_mul]

include h in
theorem second :
    mean q (fun i => f i ^ 2) = ∑ p ∈ S, mean q (fun i => F p i ^ 2) := by
  have e : (fun i => f i ^ 2) =
      fun i => ∑ p ∈ S, ∑ r ∈ S, F p i * F r i := by
    funext i
    rw [sq,h.expand,sum_mul]
    simp only [mul_sum]
  rw [e,sum q S (fun p i => ∑ r ∈ S, F p i * F r i)]
  apply sum_congr rfl
  intro p m
  rw [sum q S (fun r i => F p i * F r i),sum_eq_single_of_mem p m]
  · simp only [sq]
  · exact fun r n ne => h.mixed m n ne.symm

include h in
theorem point (i : ℕ) :
    f i ^ 2 ≤ ((∑ p ∈ S, p : ℕ) : ℝ) * mean q (fun i => f i ^ 2) := by
  have positive : ∀ p ∈ S, (0:ℝ) < p := fun p m => by exact_mod_cast h.pos m
  have p := Finset.sum_pos positive (show S.Nonempty from ⟨1,h.constant⟩)
  rw [h.second,h.expand i,Nat.cast_sum,mul_comm]
  apply (div_le_iff₀ p).mp
  refine (sq_sum_div_le_sum_sq_div S (fun p => F p i) positive).trans ?_
  apply sum_le_sum
  intro r m
  exact residue_max (h.pos m) ((h.size r m).trans (by nlinarith : q ≤ q^2))
    (h.period r m) i

include h in
theorem max_square (i : ℕ) :
    f i ^ 2 ≤ ((q+1:ℕ):ℝ) * mean q (fun i => f i ^ 2) :=
  (h.point i).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h.budget)
    (nonneg q fun _ => sq_nonneg _))

def chance (q : ℕ) (f : ℕ → ℝ) := mean q (fun i => if f i ≠ 0 then 1 else 0)

include h in
theorem hit (w : ∃ i, f i ≠ 0) : 1 / ((q+1:ℕ):ℝ) ≤ chance q f := by
  obtain ⟨i,u⟩ := w
  let A := mean q (fun i => f i ^ 2)
  let r : ℝ := ((q+1:ℕ):ℝ)
  have p : 0 < r := by unfold r; positivity
  have z : 0 < r*A := (sq_pos_of_ne_zero u).trans_le (h.max_square i)
  have t : A ≤ (r*A) * chance q f := by
    rw [chance,← scale]
    apply mono
    intro j
    split
    · simpa only [mul_one] using h.max_square j
    · rename_i e
      simp [not_ne_iff.mp e]
  have a : 0 < A := pos_of_mul_pos_right z p.le
  apply (div_le_iff₀ p).mpr
  apply le_of_mul_le_mul_left _ a
  rw [mul_one]
  exact t.trans_eq (by ring)
end Spectrum

end Moment

end
end WSA
