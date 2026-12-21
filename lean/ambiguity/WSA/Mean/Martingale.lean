import WSA.Mean.Rank

/-! The exact martingale variance identity and the q⁵D² bound over the independent V1 samples. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Mean

open ReversalCore Rotation Energy
variable {Q : Type} [Fintype Q] {T : Tab Q} {P : Perm Q} {q t n : ℕ} {r : Col Q} {u : Word}

def normSq (T : Tab Q) (r : Col Q) (u : Word) : ℚ := ∑ i, (act T u r i)^2

def sumSq (T : Tab Q) (r : Col Q) (u : Word) : List ℕ → ℚ
  | [] => 0
  | a::l => change T r u a + sumSq T r (u++turn a) l

def limitSq (q t : ℕ) := q^5 * (q^t)^2

theorem normSq_nonneg (T : Tab Q) (r : Col Q) (u : Word) : 0 ≤ normSq T r u :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem sumSq_nonneg (T : Tab Q) (r : Col Q) (u : Word) (l : List ℕ) : 0 ≤ sumSq T r u l := by
  induction l generalizing u with
  | nil => exact le_rfl
  | cons a l ih => exact add_nonneg (change_nonneg _ _ _ a) (ih _)

theorem Sharp.martingale (w : Sharp T P q t r) (s : Spins T P) (size : Fintype.card Q ≤ q)
    (hq : 2 ≤ q) (u : Word) (i : Q) :
    (sample (q^2-1)).avg (fun a => act T (u++turn a) r i) = act T u r i := by
  rw [act_drift,w.drift s size hq]

theorem square_avg {D : Draw ℕ} {v : ℕ → ℚ} {x : ℚ} (h : D.avg v = x) :
    D.avg (fun a => squared x (v a)) = D.avg (fun a => (v a)^2) - x^2 := by
  have g (a : ℕ) : squared x (v a) = (v a)^2 - (2*x)*v a + x^2 := by unfold squared; ring
  simp_rw [g]
  rw [Draw.avg_add,Draw.avg_sub,Draw.avg_smul,h,Draw.avg_const]
  ring

theorem Sharp.variance_step (w : Sharp T P q t r) (s : Spins T P)
    (size : Fintype.card Q ≤ q) (hq : 2 ≤ q) (u : Word) :
    (sample (q^2-1)).avg (change T r u) =
      (sample (q^2-1)).avg (fun a => normSq T r (u++turn a)) - normSq T r u := by
  unfold change normSq
  rw [Draw.avg_sum,Draw.avg_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => square_avg (w.martingale s size hq u i)

theorem Sharp.variance (w : Sharp T P q t r) (s : Spins T P)
    (size : Fintype.card Q ≤ q) (hq : 2 ≤ q) (u : Word) (n : ℕ) :
    (trial (q^2-1) n).avg (sumSq T r u) =
      (trial (q^2-1) n).avg (fun l => normSq T r (u++word l)) - normSq T r u := by
  induction n generalizing u with
  | zero => simp [trial,word,sumSq]
  | succ n ih =>
    rw [trial,Draw.avg_zip,Draw.avg_zip]
    simp only [sumSq,Draw.avg_add,Draw.avg_const,ih,Draw.avg_sub,word,← List.append_assoc]
    rw [w.variance_step s size hq]
    ring

theorem Sharp.upper (w : Sharp T P q t r) (e : EU T) (size : Fintype.card Q ≤ q) (u : Word) :
    normSq T r u ≤ (limitSq q t : ℚ) := by
  have h (i : Q) : (act T u r i)^2 ≤ (((q^2*q^t:ℕ):ℚ))^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (w.cap e size u i).le _
  unfold normSq
  refine (sum_le_sum (fun i _ => h i)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) (sq_nonneg _)).trans ?_
  simp only [limitSq,Nat.cast_mul,Nat.cast_pow]
  exact le_of_eq (by ring)

theorem Sharp.variance_bound (w : Sharp T P q t r) (s : Spins T P) (e : EU T)
    (size : Fintype.card Q ≤ q) (hq : 2 ≤ q) (n : ℕ) :
    (trial (q^2-1) n).avg (sumSq T r []) =
      (trial (q^2-1) n).avg (fun l => normSq T r (word l)) - ∑ i, (r i)^2 ∧
    (trial (q^2-1) n).avg (sumSq T r []) ≤ (limitSq q t:ℚ) := by
  rw [w.variance s size hq]
  refine ⟨?_,(sub_le_self _ (normSq_nonneg _ _ _)).trans (Draw.avg_le fun l _ => w.upper e size _)⟩
  simp [normSq]

theorem Sharp.change_bound (w : Sharp T P q t r) (s : Spins T P) (e : EU T)
    (size : Fintype.card Q ≤ q) (hq : 2 ≤ q) (u : Word) (l : List ℕ) (g : Changed T r u l) :
    1 ≤ sumSq T r u l := by
  induction l generalizing u with
  | nil => exact False.elim g
  | cons a l ih =>
    rw [sumSq]
    rcases g with h|h
    · rw [act_cat,Module.End.mul_apply] at h
      exact (change_pos (w.standard s size (by omega)) e size h).trans
        (le_add_of_nonneg_right (sumSq_nonneg _ _ _ _))
    exact (ih _ h).trans (le_add_of_nonneg_left (change_nonneg _ _ _ _))

theorem Sharp.prob_bound (w : Sharp T P q t r) (s : Spins T P) (e : EU T)
    (size : Fintype.card Q ≤ q) (hq : 2 ≤ q) (u : Word) (n : ℕ) :
    prob T r (q^2-1) n u ≤ (trial (q^2-1) n).avg (sumSq T r u) := by
  apply Draw.avg_mono
  intro l _
  split
  · exact w.change_bound s e size hq _ _ (by assumption)
  · exact sumSq_nonneg _ _ _ _

end Mean

end
end WSA
