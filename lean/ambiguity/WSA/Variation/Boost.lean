import WSA.Variation.Telescope

/-! Finite amplification by independent concatenation and a uniform choice over labelled tables. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {Q : Type} [Fintype Q] {T : Tab Q} {f : Equiv.Perm Q} {r : Col Q}
  {q t n : ℕ} {u : Word}

namespace Rotation
open Energy

def rounds (q t : ℕ) := 2 * (q+1)^t * budget q t

def attempt (q t : ℕ) := trials (block q) (rounds q t)

theorem rounds_pos (hq : 2 ≤ q) (t : ℕ) : 0 < rounds q t := by
  have p : 0 < q := by omega
  unfold rounds budget cap
  positivity

theorem half (hq : 2 ≤ q) (w : Weight T f q t r) (e : EU T) (size : Fintype.card Q ≤ q)
    (s : Spins T f) (cycles : PrimeCycles f t) :
    (attempt q t).avg (failure T r q) ≤ 1/2 := by
  have pos := le_trans zero_le_one (fee_one q t)
  have g := telescope (pot := fun v => fee q t * potential T r q t v)
    (fun v => mul_nonneg pos (Energy.nonneg w e size v))
    (failure_le s w.fixed size) (pays_block w e size s cycles) (rounds q t) []
  have h : (0:ℚ) < rounds q t := by exact_mod_cast rounds_pos hq t
  apply le_of_mul_le_mul_left _ h
  simp only [List.nil_append] at g
  refine g.trans ((mul_le_mul_of_nonneg_left (upper size [] T r t) pos).trans ?_)
  rw [rounds,fee,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  exact le_of_eq (by ring)

end Rotation

def missed (P : Word → Prop) (u : Word) : ℚ := if P u then 0 else 1

variable {D : Draw Word} {P : Word → Prop}

theorem amplify (persist : ∀ u v z, P v → P (u++v++z)) (half : D.avg (missed P) ≤ 1/2)
    (n : ℕ) : (trials D n).avg (missed P) ≤ (1/2:ℚ)^n := by
  induction n with
  | zero =>
    rw [trials, Draw.avg_certain, pow_zero]
    unfold missed
    split <;> norm_num
  | succ n ih =>
    rw [trials,Draw.avg_zip,pow_succ]
    have m (v : Word) :
        (trials D n).avg (fun z => missed P (v++z)) ≤ (1/2:ℚ)^n * missed P v := by
      by_cases h : P v
      · rw [show missed P v = 0 by simp [missed,h],mul_zero]
        exact Draw.avg_le (fun z _ => by simp [missed,show P (v++z) by simpa using persist [] v z h])
      · rw [show missed P v = 1 by simp [missed,h],mul_one]
        refine le_trans (Draw.avg_mono _ ?_) ih
        intro z _
        unfold missed
        by_cases k : P z
        · simp [k,show P (v++z) by simpa using persist v z [] k]
        · rw [if_neg k]
          split <;> norm_num
    refine le_trans (Draw.avg_mono _ (fun v _ => m v)) ?_
    rw [Draw.avg_smul]
    exact mul_le_mul_of_nonneg_left half (by positivity)

theorem choose_all {I : Type} [Fintype I] (ok : I → Word → Prop)
    (persist : ∀ i u v z, ok i v → ok i (u++v++z))
    (half : ∀ i, D.avg (missed (ok i)) ≤ 1/2) (small : Fintype.card I < 2^n) :
    ∃ u, (trials D n).Gets u ∧ ∀ i, ok i u := by
  have le : (trials D n).avg (fun v => ∑ i, missed (ok i) v) ≤
      (Fintype.card I : ℚ)*(1/2:ℚ)^n := by
    rw [Draw.avg_sum]
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => amplify (persist i) (half i) n)
  obtain ⟨v,h,a⟩ := Draw.select le
  have g : (Fintype.card I : ℚ)*(1/2:ℚ)^n < 1 := by
    rw [one_div,inv_pow,← div_eq_mul_inv,div_lt_one (by positivity)]
    exact_mod_cast small
  refine ⟨v,h,fun i => ?_⟩
  have b := Finset.single_le_sum (f := fun i => missed (ok i) v)
    (fun j _ => by change 0 ≤ missed (ok j) v; unfold missed; split <;> norm_num) (Finset.mem_univ i)
  apply Classical.byContradiction
  intro e
  have l := b.trans_lt (a.trans_lt g)
  simp [missed,e] at l

end
end WSA
