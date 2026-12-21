import WSA.Variation.Trial

/-! A finite telescoping estimate for the success probability of a whole trial. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {Q : Type} [Fintype Q] {T : Tab Q} {f : Equiv.Perm Q} {r : Col Q}
  {q t n : ℕ} {u : Word}

namespace Rotation
open Energy

theorem pays_trial (w : Weight T f q t r) (e : EU T) (size : Fintype.card Q ≤ q)
    (n : ℕ) (u : Word) :
    (trial q n).avg (fun l => potential T r q t (u++word l)) +
      prob T r q n u ≤ potential T r q t u := by
  induction n generalizing u with
  | zero => simp [prob,trial,word,Changed]
  | succ n ih =>
    rw [trial,Draw.avg_zip,prob_succ,← Draw.avg_add]
    refine le_trans ?_ (pays_change w e size u)
    rw [← Draw.avg_add]
    apply Draw.avg_mono
    intro a _
    simp only [word,← List.append_assoc]
    have g : nextProb T r q n u a ≤ prob T r q n (u++turn a) + change T r u a := by
      unfold nextProb
      split
      · rename_i h
        exact (change_pos w e size h).trans (le_add_of_nonneg_left (prob_nonneg _ _ _ _ _))
      · exact le_add_of_nonneg_right (change_nonneg _ _ _ _)
    refine le_trans (add_le_add le_rfl g) ?_
    rw [← add_assoc]
    exact add_le_add (ih (u++turn a)) le_rfl

def failure (T : Tab Q) (r : Col Q) (q : ℕ) (u : Word) : ℚ :=
  if Settled T r q u then 0 else 1

theorem failure_le (s : Spins T f) (p : Fixed f r) (size : Fintype.card Q ≤ q)
    (u v : Word) : failure T r q (u++v) ≤ failure T r q u := by
  unfold failure
  split
  · split <;> norm_num
  · rename_i h
    rw [if_neg (fun m => h (m.suffix s p size v))]

theorem pays_block (w : Weight T f q t r) (e : EU T) (size : Fintype.card Q ≤ q)
    (s : Spins T f) (cycles : PrimeCycles f t) (u : Word) :
    failure T r q u + (block q).avg (fun v => fee q t * potential T r q t (u++v)) ≤
      fee q t * potential T r q t u := by
  have pos := le_trans zero_le_one (fee_one q t)
  have h : failure T r q u ≤ fee q t * prob T r q q u := by
    unfold failure
    split
    · exact mul_nonneg pos (prob_nonneg _ _ _ _ _)
    · exact chance s w.fixed size cycles (by assumption)
  rw [Draw.avg_smul,block,Draw.avg_map,add_comm]
  exact (add_le_add le_rfl h).trans (by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (pays_trial w e size q u) pos)

end Rotation

def trials (D : Draw Word) : ℕ → Draw Word
  | 0 => Draw.certain []
  | n+1 => D.zip (trials D n) (· ++ ·)

theorem trials_size {D : Draw Word} {k d : ℕ} (size : ∀ v, D.Gets v → k ≤ v.length ∧ v.length ≤ d)
    (h : (trials D n).Gets u) : n*k ≤ u.length ∧ u.length ≤ n*d := by
  induction n generalizing u with
  | zero =>
    obtain ⟨i,rfl⟩ := h
    simp [trials, Draw.certain]
  | succ n ih =>
    rw [trials] at h
    obtain ⟨⟨a,i⟩,rfl⟩ := h
    obtain ⟨r,s⟩ := ih ((trials D n).gets i)
    obtain ⟨t,g⟩ := size _ (D.gets a)
    change (n+1)*k ≤ (D.pick a ++ (trials D n).pick i).length ∧
        (D.pick a ++ (trials D n).pick i).length ≤ (n+1)*d
    rw [List.length_append,Nat.succ_mul,Nat.succ_mul]
    omega

theorem telescope {D : Draw Word} {loss pot : Word → ℚ} (p : ∀ u, 0 ≤ pot u)
    (m : ∀ u v, loss (u++v) ≤ loss u)
    (a : ∀ u, loss u + D.avg (fun v => pot (u++v)) ≤ pot u) (n : ℕ) (u : Word) :
    (n:ℚ) * (trials D n).avg (fun v => loss (u++v)) ≤ pot u := by
  induction n generalizing u with
  | zero => simpa only [Nat.cast_zero,zero_mul] using p u
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    refine (add_le_add (Draw.avg_le (fun v _ => m u v)) ?_).trans (a u)
    rw [trials,Draw.avg_zip,← Draw.avg_smul]
    apply Draw.avg_mono
    intro v _
    simpa only [List.append_assoc] using ih (u++v)

end
end WSA
