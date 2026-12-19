import Ratio.Schedule

/-! A direct analysis of the degree chosen in §5 of the 2026 paper.
The only facts about identities needed here are positivity and the
eventual inequality on their logarithms. -/
namespace WordSeparation.Ratio.Floor
open ReversalCore Real
noncomputable section

def root (L : ℕ) : ℝ := (log L * log (log L)) ^ (1/3 : ℝ)
def degree (η : ℝ) (L : ℕ) : ℕ := ⌊exp (η * root L)⌋₊

variable {x t η C : ℝ} {n N L : ℕ}

theorem threshold (η : ℝ) (N : ℕ) :
    ∃ B : ℕ, ∀ L : ℕ, B ≤ L → 0 < (L:ℝ) ∧ 0 < log L ∧ 1 ≤ log (log L) ∧
      6 * (N:ℝ) ≤ log (log L) ∧ 192 ≤ log (log L) ∧
      -6*log (η/2) ≤ log (log L) := by
  let y : ℝ := 6*N + 192 + 6*|log (η/2)|
  obtain ⟨B,h⟩ := exists_nat_gt (exp (exp y))
  refine ⟨B,fun L b => ?_⟩
  have v := h.trans_le (by exact_mod_cast b : (B:ℝ) ≤ L)
  have p := (exp_pos _).trans v
  have s := log_lt_log (exp_pos _) v
  rw [log_exp] at s
  have q := (exp_pos _).trans s
  have z := log_lt_log (exp_pos _) s
  rw [log_exp] at z
  unfold y at z
  have a := abs_nonneg (log (η/2))
  have g := neg_le_abs (log (η/2))
  have r := Nat.cast_nonneg (α:=ℝ) N
  exact ⟨p,q,by linarith,by linarith,by linarith,by linarith⟩

theorem cube (ht : 0 < log L) (hw : 1 ≤ log (log L)) :
    root L ^ 3 = log L * log (log L) := by
  have h : 0 ≤ log L * log (log L) := mul_nonneg ht.le (by linarith)
  unfold root
  rw [← Real.rpow_mul_natCast h]
  norm_num

theorem log_root (p : 0 < η) (ht : 0 < log L) (hw : 1 ≤ log (log L))
    (base : -6*log (η/2) ≤ log (log L)) :
    0 < η*root L ∧ log (log L) ≤ 6*log (η*root L/2) := by
  have w : 0 < log (log L) := by linarith
  have m := mul_pos ht w
  have q : 0 < root L := rpow_pos_of_pos m _
  refine ⟨mul_pos p q,?_⟩
  rw [show η*root L/2 = η/2 * root L by ring,log_mul (by positivity) q.ne',
    root,log_rpow m,log_mul ht.ne' w.ne']
  linarith [log_nonneg hw]

theorem round_down (hx : 32 ≤ x) :
    0 < ⌊exp x⌋₊ ∧ x - 1 ≤ log (⌊exp x⌋₊:ℝ) ∧ log (⌊exp x⌋₊:ℝ) ≤ x := by
  have hn := (Nat.one_le_floor_iff (exp x)).mpr (Real.one_le_exp_iff.mpr (by linarith))
  have g : (1:ℝ) ≤ ⌊exp x⌋₊ := by exact_mod_cast hn
  have p : 0 < (⌊exp x⌋₊:ℝ) := by linarith
  have h : exp x ≤ 2*(⌊exp x⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one (exp x)]
  have l := Real.log_le_log (exp_pos _) h
  rw [log_exp,log_mul (by norm_num) p.ne'] at l
  exact ⟨hn,by linarith [two_high],(log_le_iff_le_exp p).mpr (Nat.floor_le (exp_pos _).le)⟩

/-- Absorb the reverse reader cost with an explicit fraction of the exponent. -/
theorem reader (hn : 2 ≤ n) (hx : 32 ≤ x) (lo : x-1 ≤ log n) (hi : log n ≤ x) :
    exp (x/4)*states n ≤ (n:ℝ) := by
  have p : 0 < x/4 := by linarith
  have d : log 248 ≤ 8 := by
    have e := log_le_log (by norm_num : (0:ℝ) < 248) (by norm_num : (248:ℝ) ≤ 2^8)
    rw [log_pow] at e
    norm_num at e
    linarith [two_high]
  have z : 62*x ≤ exp (x/2) := by
    rw [show 62*x = 248*(x/4) by ring,← log_le_iff_le_exp (by positivity),
      log_mul (by norm_num) p.ne']
    linarith [log_le_sub_one_of_pos p]
  have k := (states_coarse hn).trans (by linarith : 62*log n ≤ 62*x)
  have a := mul_le_mul_of_nonneg_left (k.trans z) (exp_pos (x/4)).le
  rw [← exp_add] at a
  exact a.trans ((exp_le_exp.mpr (by linarith : x/4+x/2 ≤ log n)).trans_eq
    (exp_log (by exact_mod_cast (by omega : 0 < n))))

theorem large_degree (p : 0 < η) (N : ℕ) :
    ∃ B : ℕ, ∀ L : ℕ, B ≤ L →
      let x := η * root L
      let n := degree η L
      0 < (L:ℝ) ∧ 0 < log L ∧ 1 ≤ log (log L) ∧
      2 ≤ n ∧ N ≤ n ∧ log n ≤ x ∧ log (log L) ≤ 6 * log (log n) ∧
      exp (x/4)*states n ≤ (n:ℝ) := by
  obtain ⟨B,b⟩ := threshold η N
  refine ⟨B,fun L a => ?_⟩
  obtain ⟨pl,pt,w,wn,hi,base⟩ := b L a
  let x := η * root L
  let n := degree η L
  obtain ⟨px,le⟩ := log_root p pt w base
  have adj := log_le_sub_one_of_pos (by linarith : 0 < η*root L/2)
  have hx : 32 ≤ x := by unfold x; linarith
  obtain ⟨pn,d,e⟩ := round_down hx
  have u : 0 < (n:ℝ) := by exact_mod_cast pn
  have f := log_le_sub_one_of_pos u
  change x-1 ≤ log n at d
  change log (log L) ≤ 6*log (x/2) at le
  change log (x/2) ≤ x/2-1 at adj
  have j : 2 ≤ n := by exact_mod_cast (show (2:ℝ) ≤ n by linarith)
  have g := log_le_log (by linarith : 0 < x/2) (by linarith : x/2 ≤ log n)
  exact ⟨pl,pt,w,j,by exact_mod_cast (show (N:ℝ) ≤ n by linarith),
    e,by linarith,reader j hx d e⟩

end
end WordSeparation.Ratio.Floor
