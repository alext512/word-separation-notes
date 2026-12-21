import WSA.Mean.Martingale

/-! Expected number of changed groups, exact group count and both half-probability bounds. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Mean

open ReversalCore Rotation
variable {Q : Type} [Fintype Q] {T : Tab Q} {P : Perm Q} {q t n : ℕ} {r : Col Q} {u : Word}

def group (q : ℕ) := trials (law q) q

def groups (q t : ℕ) := 2 * limitSq q t * (q+1)^t

def attempt (q t : ℕ) := trials (group q) (groups q t)

def expected (T : Tab Q) (r : Col Q) (q : ℕ) : ℕ → Word → ℚ
  | 0, _ => 0
  | n+1, u => prob T r (q^2-1) q u + (group q).avg (fun v => expected T r q n (u++v))

theorem Sharp.groups_upper (w : Sharp T P q t r) (s : Spins T P) (e : EU T)
    (size : Fintype.card Q ≤ q) (hq : 2 ≤ q) (n : ℕ) (u : Word) :
    expected T r q n u ≤ (trials (group q) n).avg
      (fun v => normSq T r (u++v)) - normSq T r u := by
  induction n generalizing u with
  | zero => simp [expected,trials]
  | succ n ih =>
    rw [trials,Draw.avg_zip,expected]
    have a := w.prob_bound s e size hq u q
    rw [w.variance s size hq,trial_eq q q (fun v => normSq T r (u++v))] at a
    refine le_trans (add_le_add a ((group q).avg_mono (fun v _ => ih (u++v)))) ?_
    rw [Draw.avg_sub]
    simp only [group,List.append_assoc]
    exact le_of_eq (by ring)

theorem Sharp.groups_lower (w : Sharp T P q t r) (s : Spins T P)
    (cy : PrimeCycles P t) (size : Fintype.card Q ≤ q) (hq : 2 ≤ q) (n : ℕ) (u : Word) :
    (n:ℚ) * (trials (group q) n).avg (fun v => failure T r q (u++v)) ≤
      fee q t * expected T r q n u := by
  induction n generalizing u with
  | zero => simp [expected]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm,expected,mul_add]
    apply add_le_add
    · refine (Draw.avg_le (fun v _ => failure_le s w.fixed size u v)).trans ?_
      unfold Rotation.failure
      split
      · exact mul_nonneg (zero_le_one.trans (fee_one _ _)) (prob_nonneg _ _ _ _ _)
      · exact Moment.chance cy size hq s w.fixed (by assumption)
    · rw [trials,Draw.avg_zip,← Draw.avg_smul,← Draw.avg_smul]
      apply Draw.avg_mono
      intro v _
      simpa only [List.append_assoc] using ih (u++v)

theorem groups_pos (hq : 2 ≤ q) (t : ℕ) : 0 < groups q t := by
  have g : 0 < q := by omega
  unfold groups limitSq
  positivity

theorem Sharp.half (w : Sharp T P q t r) (s : Spins T P) (e : EU T)
    (cy : PrimeCycles P t) (size : Fintype.card Q ≤ q) (hq : 2 ≤ q) :
    (attempt q t).avg (failure T r q) ≤ 1/2 := by
  have a := w.groups_lower s cy size hq (groups q t) []
  have b := (w.groups_upper s e size hq (groups q t) []).trans
    ((sub_le_self _ (normSq_nonneg _ _ _)).trans (Draw.avg_le fun v _ => w.upper e size _))
  simp only [List.nil_append] at a
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < groups q t by exact_mod_cast groups_pos hq t)
  refine a.trans ((mul_le_mul_of_nonneg_left b (zero_le_one.trans (fee_one _ _))).trans ?_)
  rw [groups,fee,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem enough (hq : 2 ≤ q) (t : ℕ) : 2*q^3*q^t ≤ q*groups q t := by
  have a : 1 ≤ q := by omega
  have p := Nat.pow_le_pow_right a (show 3 ≤ 5 by decide)
  have g : 1 ≤ q^t := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  have h : q^t ≤ (q^t)^2 := by nlinarith
  unfold groups limitSq
  calc
    _ ≤ 2*(q^5*(q^t)^2) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ p) h
    _ ≤ _ := le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < (q+1)^t))
      (Nat.le_mul_of_pos_left _ a)

theorem half_zero [DecidableEq Q] (s : Spins T P) (e : EU T) (kill : ¬ CompletePaths T)
    (cy : PrimeCycles P t) (size : Fintype.card Q ≤ q) (hq : 2 ≤ q) :
    (attempt q t).avg (live T) ≤ 1/2 := by
  rw [attempt,group,trials_repeat]
  exact half_death s e kill cy size hq (enough hq t)

end Mean

end
end WSA
