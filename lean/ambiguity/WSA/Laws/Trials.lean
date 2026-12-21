import WSA.Laws.Words

/-! A positive equal-length identity for an arbitrary list of candidate exponents. -/
namespace WSA
open ReversalCore Equiv Finset
open scoped Classical
noncomputable section

namespace Laws

abbrev Run := Bool × ℕ
def expand (w : List Run) : Word := w.flatMap (fun x => List.replicate x.2 x.1)
def undo (d : ℕ) (x : Run) : Run := (x.1,d - x.2 % d)
def back (d : ℕ) (w : List Run) := w.reverse.map (undo d)

def trials : List ℕ → Bool → List Run
  | [], a => [(a,1)]
  | d::L, a => trials L a ++ back d (trials L false) ++ trials L (!a)

variable {d D : ℕ} {L : List ℕ} {M : Type} [Group M] {T : Bool → M}

theorem undo_power (pos : 0 < d) (ord : ∀ a, T a ^ d = 1) (x : Run) :
    (T (undo d x).1) ^ (undo d x).2 = (T x.1 ^ x.2)⁻¹ := by
  change T x.1 ^ (d - x.2 % d) = _
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add]
  have e : d - x.2 % d + x.2 = d * (x.2 / d + 1) := by
    have r := Nat.mod_add_div x.2 d
    have n := Nat.mod_lt x.2 pos
    rw [Nat.mul_succ]
    omega
  rw [e,pow_mul,ord,one_pow]

theorem eval_expand (T : Bool → M) (w : List Run) :
    eval T (expand w) = eval (fun x : Run => T x.1 ^ x.2) w := by
  rw [expand,eval_flat]
  simp [eval]

theorem eval_back (pos : 0 < d) (ord : ∀ a, T a ^ d = 1) (w : List Run) :
    eval T (expand (back d w)) = (eval T (expand w))⁻¹ := by
  rw [eval_expand,eval_expand]
  induction w with
  | nil => simp [back]
  | cons x w ih =>
    rw [show back d (x::w) = back d w ++ [undo d x] by simp [back],eval_cat,
      eval_single,undo_power pos ord,ih,eval_cons,mul_inv_rev]

theorem expand_cat (w v : List Run) : expand (w++v) = expand w ++ expand v := by
  simp [expand]

theorem trials_begin (L : List ℕ) (a : Bool) : ∃ v, expand (trials L a) = a::v := by
  induction L with
  | nil => exact ⟨[],rfl⟩
  | cons d L ih =>
    obtain ⟨v,e⟩ := ih
    rw [trials,expand_cat,expand_cat,e]
    exact ⟨_,rfl⟩

theorem trials_same (L : List ℕ) : (expand (trials L true)).length =
    (expand (trials L false)).length := by
  cases L with
  | nil => rfl
  | cons d L =>
    simp only [trials,expand_cat,List.length_append,Bool.not_true,Bool.not_false]
    omega

theorem trials_blocks (L : List ℕ) (a : Bool) : (trials L a).length = 3^L.length := by
  induction L generalizing a with
  | nil => rfl
  | cons d L ih =>
    simp only [trials,back,List.length_append,List.length_map,List.length_reverse,ih,
      List.length_cons,pow_succ]
    omega

theorem trials_max (pos : 0 < D) (size : ∀ d ∈ L, d ≤ D) (a : Bool) :
    ∀ x ∈ trials L a, x.2 ≤ D := by
  induction L generalizing a with
  | nil => intro x t; simpa [show x = (a,1) by simpa [trials] using t] using pos
  | cons d L ih =>
    intro x h
    rw [trials,List.mem_append,List.mem_append] at h
    have v := ih (fun i l => size i (List.mem_cons_of_mem _ l))
    rcases h with (t|t)|t
    · exact v a _ t
    · obtain ⟨y,_,rfl⟩ := List.mem_map.mp t
      exact (Nat.sub_le _ _).trans (size d List.mem_cons_self)
    · exact v (!a) _ t

def trialCode (L : List ℕ) : Code where
  word a := expand (trials L a)
  len := (expand (trials L false)).length
  same a := by cases a; rfl; exact trials_same L
  diff := by
    obtain ⟨x,e⟩ := trials_begin L false
    obtain ⟨y,f⟩ := trials_begin L true
    rw [e,f]
    simp

theorem trials_cost (pos : 0 < D) (size : ∀ d ∈ L, d ≤ D) :
    (trialCode L).len ≤ 3^L.length * D := by
  have F (w : List Run) (h : ∀ x ∈ w, x.2 ≤ D) : (expand w).length ≤ w.length*D := by
    induction w with
    | nil => simp [expand]
    | cons x w ih =>
      rw [show expand (x::w) = List.replicate x.2 x.1 ++ expand w by rfl,
        List.length_append,List.length_replicate,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add (ih (fun _ a => h _ (List.mem_cons_of_mem _ a))) (h x List.mem_cons_self)
  rw [← trials_blocks L false]
  exact F _ (trials_max pos size false)

theorem trials_law (pos : 0 < d) (mem : d ∈ L) (ord : ∀ a, T a ^ d = 1) :
    (trialCode L).law T := by
  change eval T (expand (trials L false)) = eval T (expand (trials L true))
  induction L with
  | nil => simp at mem
  | cons x L ih =>
    simp only [trials,expand_cat,eval_cat,Bool.not_true,Bool.not_false]
    rcases List.mem_cons.mp mem with rfl|a
    · rw [eval_back pos ord,mul_inv_cancel,one_mul,inv_mul_cancel_right]
    · rw [ih a]

end Laws

end
end WSA
