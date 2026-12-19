import Arithmetic.Common

/-! Candidate moduli for the separator. Weight modulus q by the rounded
binary logarithm of the factor by which it grows lcm(1,...,q).
This avoids needing any prime distribution theorem. -/
namespace WordSeparation.Arithmetic.Clocks

variable {x n b i : ℕ}

def factor (i : ℕ) := M (i+1) / M i
def weight (i : ℕ) := Nat.clog 2 (factor i)
def pool : ℕ → List ℕ
  | 0 => []
  | i+1 => List.replicate (weight i) (i+1) ++ pool i

theorem step (i : ℕ) : M i * factor i = M (i+1) := by
  apply Nat.mul_div_cancel'
  rw [M]
  exact Nat.dvd_lcm_left _ _

theorem factor_pos (i : ℕ) : 0 < factor i := by
  have p := M_pos (i+1)
  rw [← step] at p
  exact Nat.pos_of_mul_pos_left p

theorem charge (h : i+1 ∣ x) :
    Nat.gcd (M i) x * factor i ∣ Nat.gcd (M (i+1)) x := by
  apply Nat.dvd_gcd
  · rw [← step i]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) dvd_rfl
  have f : M (i+1) ∣ Nat.lcm (M i) x := by
    rw [M]
    exact Nat.lcm_dvd (Nat.dvd_lcm_left _ _) (dvd_trans h (Nat.dvd_lcm_right _ _))
  apply Nat.dvd_of_mul_dvd_mul_left (M_pos i)
  rw [mul_left_comm,step,← Nat.gcd_mul_lcm (M i) x]
  exact Nat.mul_dvd_mul_left _ f

theorem weight_le (i : ℕ) : 2^(weight i) ≤ (factor i)^2 := by
  rcases Nat.eq_or_lt_of_le (factor_pos i) with h|h
  · simp [weight,← h]
  have w : 0 < weight i := Nat.clog_pos (by decide) h
  have v := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
  rw [← Nat.sub_add_cancel w,Nat.pow_succ,pow_two]
  exact Nat.mul_le_mul v.le h

theorem pool_covers (n : ℕ) : M n ≤ 2^(pool n).length := by
  induction n with
  | zero => simp [M,pool]
  | succ n ih =>
    rw [pool,List.length_append,List.length_replicate,add_comm (weight n),pow_add,← step]
    exact Nat.mul_le_mul ih (Nat.le_pow_clog (by decide) _)

theorem enough (b : ℕ) : b ≤ (pool (2*b+2)).length := by
  have aux : 2*b+3 ≤ 2^(b+2) := by
    induction b with
    | zero => decide
    | succ b ih =>
      rw [show b+1+2=b+2+1 by omega,Nat.pow_succ]
      omega
  have h := (M_lower (2*b+2)).trans (Nat.mul_le_mul aux (pool_covers _))
  rw [← pow_add] at h
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  omega

theorem inside (h : i ∈ pool n) : 2 ≤ i ∧ i ≤ n := by
  induction n with
  | zero => simp [pool] at h
  | succ n ih =>
    rw [pool,List.mem_append] at h
    rcases h with m|m
    · obtain ⟨p,rfl⟩ := List.mem_replicate.mp m
      cases n with
      | zero => simp [weight,factor,M] at p
      | succ n => omega
    exact ⟨(ih m).1,(ih m).2.trans (Nat.le_succ _)⟩

def bad (x : ℕ) (ps : List ℕ) := ps.filter (fun i => decide (i ∣ x))

theorem bad_weight (x n : ℕ) :
    2^(bad x (pool n)).length ≤ (Nat.gcd (M n) x)^2 := by
  induction n with
  | zero => simp [bad,pool,M]
  | succ i ih =>
    rw [pool,bad,List.filter_append,List.length_append,pow_add]
    change _ * 2^(bad x (pool i)).length ≤ _
    by_cases h : i+1 ∣ x
    · have a := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left x (M_pos (i+1))) (charge h)
      have e : (List.replicate (weight i) (i+1)).filter (fun j => decide (j ∣ x)) =
          List.replicate (weight i) (i+1) := by simp [List.filter_replicate,h]
      rw [e,List.length_replicate,mul_comm]
      apply (Nat.mul_le_mul ih (weight_le _)).trans
      rw [← mul_pow]
      exact Nat.pow_le_pow_left a _
    · have a : Nat.gcd (M i) x ∣ Nat.gcd (M (i+1)) x := by
        apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
        rw [← step]
        exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_right _ _)
      have e : (List.replicate (weight i) (i+1)).filter (fun j => decide (j ∣ x)) = [] :=
        by simp [List.filter_replicate,h]
      rw [e,List.length_nil,pow_zero,one_mul]
      exact ih.trans (Nat.pow_le_pow_left
        (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left x (M_pos (i+1))) a) _)

theorem bad_bound (p : 0 < x) (h : x ≤ 2^b) (n : ℕ) :
    (bad x (pool n)).length ≤ b*2 := by
  have a := (bad_weight x n).trans (Nat.pow_le_pow_left ((Nat.gcd_le_right _ p).trans h) _)
  rw [← pow_mul] at a
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp a

end WordSeparation.Arithmetic.Clocks
