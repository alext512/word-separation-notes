import WSA.Variation.Test
import WSA.Variation.Potential

/-! The actual event of a change at one of the sampled step boundaries. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {Q : Type} [Fintype Q] {T : Tab Q} {f : Equiv.Perm Q} {r : Col Q}
  {q t n j : ℕ} {u : Word}

namespace Rotation

def trial (q : ℕ) : ℕ → Draw (List ℕ)
  | 0 => Draw.certain []
  | n+1 => (sample q).zip (trial q n) List.cons

def word : List ℕ → Word
  | [] => []
  | a::l => turn a ++ word l

def block (q : ℕ) := (trial q q).map word

theorem trial_size {l : List ℕ} (h : (trial q n).Gets l) :
    l.length = n ∧ n ≤ (word l).length ∧ (word l).length ≤ n*((q+1)^2+1) := by
  induction n generalizing l with
  | zero =>
    obtain ⟨i,rfl⟩ := h
    simp [trial,Draw.certain,word]
  | succ n ih =>
    rw [trial] at h
    obtain ⟨⟨a,i⟩,rfl⟩ := h
    obtain ⟨r,s,t⟩ := ih ((trial q n).gets i)
    have m := sample_size ((sample q).gets a)
    refine ⟨congrArg Nat.succ r,?_⟩
    change n+1 ≤ (word ((sample q).pick a :: (trial q n).pick i)).length ∧
      (word ((sample q).pick a :: (trial q n).pick i)).length ≤ _
    rw [word,List.length_append,turn,List.length_append,List.length_replicate,List.length_singleton,Nat.succ_mul]
    constructor <;> omega

theorem block_size {v : Word} (h : (block q).Gets v) :
    q ≤ v.length ∧ v.length ≤ q*((q+1)^2+1) := by
  obtain ⟨i,rfl⟩ := h
  exact (trial_size ((trial q q).gets i)).2

def Changed (T : Tab Q) (r : Col Q) (u : Word) : List ℕ → Prop
  | [] => False
  | a::l => act T (u++turn a) r ≠ act T u r ∨ Changed T r (u++turn a) l

def prob (T : Tab Q) (r : Col Q) (q n : ℕ) (u : Word) : ℚ :=
  (trial q n).avg (fun l => if Changed T r u l then 1 else 0)

def nextProb (T : Tab Q) (r : Col Q) (q n : ℕ) (u : Word) (a : ℕ) : ℚ :=
  if act T u (act T (turn a) r) ≠ act T u r then 1 else prob T r q n (u++turn a)

theorem prob_nonneg (T : Tab Q) (r : Col Q) (q n : ℕ) (u : Word) :
    0 ≤ prob T r q n u := Draw.le_avg (by intro l _; split <;> norm_num)

theorem next_nonneg (T : Tab Q) (r : Col Q) (q n : ℕ) (u : Word) (a : ℕ) :
    0 ≤ nextProb T r q n u a := by
  unfold nextProb
  split
  · exact zero_le_one
  · exact prob_nonneg _ _ _ _ _

theorem prob_succ (T : Tab Q) (r : Col Q) (q n : ℕ) (u : Word) :
    prob T r q (n+1) u = (sample q).avg (nextProb T r q n u) := by
  rw [prob,trial,Draw.avg_zip]
  apply Draw.avg_congr
  intro a _
  by_cases z : act T u (act T (turn a) r) ≠ act T u r
  · simp [Changed,nextProb,act_cat,z]
  · simp [Changed,nextProb,act_cat,z,prob]

theorem chance_layer (s : Spins T f) (p : Fixed f r) (size : Fintype.card Q ≤ q)
    (l : j ≤ n) (live : ¬ Kills (act T u) (varFlag T r j)) :
    1 ≤ fee q (toll f (varFlag T r) j) * prob T r q n u := by
  induction j generalizing n u with
  | zero =>
    exact False.elim (live (by intro x m; simp [varFlag] at m; rw [m,map_zero]))
  | succ j ih =>
    by_cases h : Kills (act T u) (varFlag T r j)
    · cases n with
      | zero => omega
      | succ n =>
        obtain ⟨x,m,⟨b,hit⟩,good⟩ := test_vector s p h live
        rw [prob_succ]
        refine fee_hit size (flag_shift s p _) h m hit (next_nonneg _ _ _ _ _) ?_
        intro a nz
        unfold nextProb
        split
        · rw [mul_one]; exact fee_one _ _
        · rename_i same
          have g := (good a nz).resolve_left same
          rw [← act_cat] at g
          exact ih (by omega) g
    · exact (ih (Nat.le_of_succ_le l) h).trans (mul_le_mul_of_nonneg_right
        (fee_mono q (toll_mono f (varFlag T r) (Nat.le_succ j))) (prob_nonneg _ _ _ _ _))

theorem chance (s : Spins T f) (p : Fixed f r) (size : Fintype.card Q ≤ q)
    (cycles : PrimeCycles f t) (live : ¬ Settled T r q u) :
    1 ≤ fee q t * prob T r q q u :=
  (chance_layer s p size le_rfl live).trans (mul_le_mul_of_nonneg_right
    (fee_mono q (cycles.toll_le (flag_mono T r) (flag_shift s p) q)) (prob_nonneg _ _ _ _ _))

end Rotation

end
end WSA
