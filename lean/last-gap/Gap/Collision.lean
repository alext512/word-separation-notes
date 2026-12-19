import Gap.Pool

/-! A clock which sees a nonzero signed count and keeps the total
scaled collision cost small. All sums use the original reference times. -/
namespace WordSeparation.Gap
open GapCore WordSeparation.Arithmetic.Clocks
variable {m U j e x b : ℕ} {a : ℕ → ℕ}

theorem harmonic (e U : ℕ) :
    span (fun i => U/i) 1 (2^e+1) ≤ (e+1)*U := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ,span_split _ (show 1 ≤ 2^e+1 by exact Nat.succ_pos _) (Nat.succ_le_succ (by have := Nat.zero_le (2^e); omega)),Nat.succ_mul]
    apply Nat.add_le_add ih
    apply le_trans (b:=span (fun _ => U/2^e) (2^e+1) (2^e*2+1))
    · exact span_le fun i h _ => Nat.div_le_div_left (by omega) (by positivity)
    rw [span_const,show 2^e*2+1-(2^e+1)=2^e by omega]
    exact Nat.mul_div_le _ _

theorem rev_harmonic (j U : ℕ) :
    span (fun i => U/(j-i)) 0 j = span (fun i => U/i) 1 (j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have sr := span_shift (fun i => U/(j+1-i)) 1 j
    rw [Nat.add_comm 1 j] at sr
    rw [span_split _ (show 0 ≤ 1 by decide) (by omega),span_one,
      ← sr,span_succ _ (show 1 ≤ j+1 by omega)]
    simp only [Nat.add_sub_add_right,Nat.sub_zero,ih,add_comm]

def row (a : ℕ → ℕ) (U j p : ℕ) :=
  span (fun i => if p ∣ a j - a i then U/(j-i) else 0) 0 j

def score (m : ℕ) (a : ℕ → ℕ) (U p : ℕ) := span (fun j => row a U j p) 0 m

theorem as_chi {A : Type} (P : Reports A) (U : ℕ) :
    score P.m P.ref U P.p = P.chi U := rfl

theorem row_sum (N U : ℕ) (inc : Increasing m a) (len : m ≤ 2^e)
    (bound : ∀ i < m, a i ≤ 2^e) (hj : j < m) :
    total (pool N) (row a U j) ≤ e*2*((e+1)*U) := by
  unfold row span
  rw [exchange]
  have h : span (fun i => U/(j-i)) 0 j ≤ (e+1)*U := by
    rw [rev_harmonic]
    exact (span_mono _ le_rfl (by omega) (by omega)).trans (harmonic e U)
  apply le_trans _ (Nat.mul_le_mul_left (e*2) h)
  rw [← span_mul]
  apply span_le
  intro i _ ij
  rw [bad_sum]
  have u : a i < a j := by
    clear h
    induction j, ij using Nat.le_induction with
    | base => exact inc i hj
    | succ k le ih => exact lt_trans (ih (by omega)) (inc k hj)
  have size := bound j hj
  exact Nat.mul_le_mul_right _ (bad_bound (by omega) (by omega) N)

theorem score_sum (N U : ℕ) (inc : Increasing m a) (len : m ≤ 2^e)
    (bound : ∀ i < m, a i ≤ 2^e) :
    total (pool N) (score m a U) ≤ 2*m*(e+1)*(e*U) := by
  unfold score span
  rw [exchange]
  have h : span (fun _ => e*2*((e+1)*U)) 0 m = 2*m*(e+1)*(e*U) := by
    rw [span_const,Nat.sub_zero]
    ac_rfl
  rw [← h]
  exact span_le fun _ _ i => row_sum N U inc len bound i

noncomputable def options (x N : ℕ) := keep (fun p => ¬ p ∣ x) (pool N)

theorem enough_options (hx : 0 < x) (hb : x ≤ 2^b) (c : ℕ) :
    c ≤ (options x (2*(2*b+c)+2)).length := by
  let ps := pool (2*(2*b+c)+2)
  have eq : total ps (fun _ => 1) = total ps (fun p =>
      (if p ∣ x then 1 else 0) + (if ¬ p ∣ x then 1 else 0)) := by
    apply total_congr
    intro p _
    split_ifs <;> omega
  have hk : total ps (fun q => if ¬ q ∣ x then 1 else 0) =
      total (keep (fun q => ¬ q ∣ x) ps) (fun _ => 1) := by
    rw [keep_count]
    apply total_congr
    intro q _
    by_cases h : q ∣ x <;> simp [h]
  rw [total_add,bad_sum,hk,total_const,total_const] at eq
  have h : (bad x ps).length ≤ b*2 := bad_bound hx hb _
  have f : 2*b+c ≤ ps.length := enough _
  change c ≤ (keep (fun p => ¬ p ∣ x) ps).length
  omega

theorem main_clock (inc : Increasing m a) (len : m ≤ 2^e)
    (bound : ∀ i < m, a i ≤ 2^e) (hx : 0 < x) (hb : x ≤ 2^b) :
    ∃ p U, 2 ≤ p ∧ p ≤ 2*(2*b+2*m*(e+1)+1)+2 ∧ ¬ p ∣ x ∧ Scale m U ∧
      score m a U p ≤ e*U := by
  obtain ⟨U,sc⟩ := scale_exists m
  let N := 2*(2*b+(2*m*(e+1)+1))+2
  have g : 2*m*(e+1)+1 ≤ (options x N).length := enough_options hx hb _
  have h := (keep_mono (fun p => ¬ p ∣ x) (pool N) _).trans (score_sum N U inc len bound)
  obtain ⟨p,hp,c⟩ := average (show 0 < (options x N).length by omega)
    (h.trans (Nat.mul_le_mul_right (e*U) (by omega)))
  obtain ⟨ok,safe⟩ := keep_iff.mp hp
  obtain ⟨lo,hi⟩ := inside ok
  exact ⟨p,U,lo,by unfold N at hi; omega,safe,sc,c⟩

end WordSeparation.Gap
