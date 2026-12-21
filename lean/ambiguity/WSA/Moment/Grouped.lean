import WSA.Moment.Orthogonal

/-! Group all equal length cycles and evaluate every integer power, including negative exponents. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Moment

open Function Cycles
variable {Q : Type} [Fintype Q] {P : Perm Q} {q t p : ℕ}

def value (P : Perm Q) (w y : Q → ℝ) (c : ℝ) (a : ℕ) :=
  c + ∑ i, w i * y (P^[a] i)

def integerValue (P : Perm Q) (w y : Q → ℝ) (c : ℝ) (a : ℤ) :=
  c + ∑ i, w i * y ((P ^ a) i)

def raw (P : Perm Q) (w y : Q → ℝ) (p a : ℕ) :=
  ∑ i : Q with minimalPeriod P i = p, w i * y (P^[a] i)

def center (P : Perm Q) (w y : Q → ℝ) (c : ℝ) (q : ℕ) :=
  (c + raw P w y 1 0) + ∑ p ∈ primes P, mean q (raw P w y p)

def term (P : Perm Q) (w y : Q → ℝ) (c : ℝ) (q p a : ℕ) :=
  if p = 1 then center P w y c q else raw P w y p a - mean q (raw P w y p)

theorem integer_value (P : Perm Q) (w y : Q → ℝ) (c : ℝ) (a : ℤ) :
    ∃ n : ℕ, integerValue P w y c a = value P w y c n := by
  let n := (a % (orderOf P:ℤ)).toNat
  have t : P ^ n = P ^ a := by
    rw [← zpow_natCast]
    have e : (n:ℤ) = a % (orderOf P:ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (orderOf_pos P).ne'))
    rw [e,zpow_mod_orderOf]
  refine ⟨n,?_⟩
  simp only [integerValue,value,← t,Perm.coe_pow]

theorem raw_period (P : Perm Q) (w y : Q → ℝ) (p : ℕ) : Periodic (raw P w y p) p := by
  intro n
  apply sum_congr rfl
  intro i m
  rw [← (mem_filter.mp m).2,iterate_add_minimalPeriod_eq]

theorem raw_one (P : Perm Q) (w y : Q → ℝ) (a : ℕ) :
    raw P w y 1 a = raw P w y 1 0 := by
  simpa only [Nat.mod_one] using (reduce (raw_period P w y 1) a).symm

theorem mem_period (P : Perm Q) (i : Q) : minimalPeriod P i ∈ insert 1 (primes P) := by
  by_cases e : P i = i
  · rw [minimalPeriod_eq_one_iff_isFixedPt.mpr e]
    exact mem_insert_self _ _
  · exact mem_insert_of_mem (prime_mem.mpr ⟨i,e,rfl⟩)

theorem period_prime (h : PrimeCycles P t) (m : p ∈ primes P) : p.Prime := by
  obtain ⟨i,e,rfl⟩ := prime_mem.mp m
  exact h.1 i e

theorem one_out (P : Perm Q) : 1 ∉ primes P := by
  intro m
  obtain ⟨i,h,e⟩ := prime_mem.mp m
  exact h (minimalPeriod_eq_one_iff_isFixedPt.mp e)

theorem budget (P : Perm Q) (size : Fintype.card Q ≤ q) :
    ∑ p ∈ insert 1 (primes P), p ≤ q+1 := by
  rw [sum_insert (one_out P),Nat.add_comm]
  exact Nat.succ_le_succ ((primes_le P).trans size)

theorem expansion (P : Perm Q) (w y : Q → ℝ) (c : ℝ) (q i : ℕ) :
    value P w y c i = ∑ p ∈ insert 1 (primes P), term P w y c q p i := by
  have h : ∑ p ∈ insert 1 (primes P), raw P w y p i =
      ∑ j : Q, w j * y (P^[i] j) :=
    sum_fiberwise_of_maps_to (g := minimalPeriod P) (fun j _ => mem_period P j) _
  have g : ∑ p ∈ primes P, term P w y c q p i =
      ∑ p ∈ primes P, (raw P w y p i - mean q (raw P w y p)) := by
    apply sum_congr rfl
    intro p m
    rw [term,if_neg (fun e : p = 1 => one_out P (e ▸ m))]
  rw [value,← h,sum_insert (one_out P),sum_insert (one_out P),raw_one,g,sum_sub_distrib,
    term,if_pos rfl,center]
  ring

theorem spectrum (h : PrimeCycles P t) (size : Fintype.card Q ≤ q) (qp : 0 < q)
    (w y : Q → ℝ) (c : ℝ) :
    Spectrum q (insert 1 (primes P)) (term P w y c q) (value P w y c) := by
  refine ⟨mem_insert_self _ _,?_,?_,budget P size,?_,?_,expansion P w y c q⟩
  · intro p m n
    exact period_prime h ((mem_insert.mp m).resolve_left n)
  · intro p m
    rcases mem_insert.mp m with rfl|e
    · exact qp
    · obtain ⟨i,_,rfl⟩ := prime_mem.mp e
      exact minimalPeriod_le_card.trans size
  · intro p _ i
    simp only [term,raw_period P w y p i]
  · intro p _ n
    unfold term
    simp only [if_neg n,sub,Moment.const,sub_self]

theorem second_moment (h : PrimeCycles P t) (size : Fintype.card Q ≤ q) (qp : 0 < q)
    (w y : Q → ℝ) (c : ℝ) :
    mean q (fun i => (value P w y c i)^2) =
      (center P w y c q)^2 + ∑ p ∈ primes P, mean q (fun i => (term P w y c q p i)^2) := by
  rw [(spectrum h size qp w y c).second,sum_insert (one_out P)]
  congr 1
  simp [term,Moment.const]

theorem uniform_square (h : PrimeCycles P t) (size : Fintype.card Q ≤ q) (qp : 0 < q)
    (w y : Q → ℝ) (c : ℝ) (z : ℤ) :
    |integerValue P w y c z|^2 ≤
        (1+∑ p ∈ primes P, (p:ℝ)) * mean q (fun i => (value P w y c i)^2) ∧
    (1+∑ p ∈ primes P, (p:ℝ)) * mean q (fun i => (value P w y c i)^2) ≤
        ((q+1:ℕ):ℝ) * mean q (fun i => (value P w y c i)^2) := by
  obtain ⟨i,e⟩ := integer_value P w y c z
  have t := spectrum h size qp w y c
  rw [e,sq_abs]
  have u := t.point i
  have v := (Nat.cast_le (α := ℝ)).mpr t.budget
  rw [sum_insert (one_out P),Nat.cast_add,Nat.cast_one,Nat.cast_sum] at u v
  exact ⟨u,mul_le_mul_of_nonneg_right v (nonneg q (fun _ => sq_nonneg _))⟩

theorem hit (h : PrimeCycles P t) (size : Fintype.card Q ≤ q) (qp : 0 < q)
    (w y : Q → ℝ) (c : ℝ) (u : ∃ z : ℤ, integerValue P w y c z ≠ 0) :
    1 / ((q+1:ℕ):ℝ) ≤
      mean q (fun i => if value P w y c i ≠ 0 then 1 else 0) := by
  obtain ⟨z,u⟩ := u
  obtain ⟨i,e⟩ := integer_value P w y c z
  exact (spectrum h size qp w y c).hit ⟨i,e ▸ u⟩

end Moment

end
end WSA
