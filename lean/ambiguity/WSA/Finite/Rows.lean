import WSA.Mean.Rows

/-! Natural number row masks for certifying the finite common-word example. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Sample

/-- A row of a relation is a natural number. Its j-th bit records endpoint j. -/
abbrev Lines := List ℕ

def bit (s i : ℕ) := s.testBit i = true

def atRow : Lines → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: A, i+1 => atRow A i

def image (s : ℕ) : Lines → ℕ
  | [] => 0
  | x :: A => if s.testBit 0 then x ||| image (s / 2) A else image (s / 2) A

/-- The selected rows of A have disjoint supports. -/
def separate (s : ℕ) : Lines → Bool
  | [] => true
  | x :: A => (if s.testBit 0 then (x &&& image (s / 2) A) == 0 else true) &&
      separate (s / 2) A

theorem bit_or (x y i : ℕ) : bit (x ||| y) i ↔ bit x i ∨ bit y i := by
  simp only [bit,Nat.testBit_or,Bool.or_eq_true]

theorem bit_and (x y i : ℕ) : bit (x &&& y) i ↔ bit x i ∧ bit y i := by
  simp only [bit,Nat.testBit_and,Bool.and_eq_true]

theorem bit_step (s i : ℕ) : bit s (i+1) ↔ bit (s/2) i := by
  simp only [bit,Nat.testBit_add_one]

theorem bit_atom (i j : ℕ) : bit (2^i) j ↔ i = j := by
  simp [bit,Nat.testBit_two_pow,eq_comm]

theorem no_bit (i : ℕ) : ¬ bit 0 i := by simp [bit]

theorem bit_image (s : ℕ) (A : Lines) (j : ℕ) :
    bit (image s A) j ↔ ∃ i < A.length, bit s i ∧ bit (atRow A i) j := by
  induction A generalizing s with
  | nil => simp [image,no_bit]
  | cons x A ih =>
    have t : bit (image s (x::A)) j ↔
        (bit s 0 ∧ bit x j) ∨ bit (image (s/2) A) j := by
      by_cases a : s.testBit 0 = true <;> simp [image,bit_or,bit,a,Nat.testBit_or]
    rw [t,ih]
    constructor
    · rintro (⟨a,b⟩|⟨i,h,c,d⟩)
      · exact ⟨0,Nat.succ_pos _,a,b⟩
      · exact ⟨i+1,Nat.succ_lt_succ h,(bit_step _ _).mpr c,d⟩
    · rintro ⟨_|i,h,c,d⟩
      · exact Or.inl ⟨c,d⟩
      · exact Or.inr ⟨i,Nat.lt_of_succ_lt_succ h,(bit_step _ _).mp c,d⟩

theorem separate_head {x s j i : ℕ} {A : Lines} (a : separate s (x::A) = true)
    (u : bit s 0) (v : bit s (i+1)) (l : i < A.length)
    (p : bit x j) (q : bit (atRow A i) j) : False := by
  have t := (bit_image _ _ _).mpr ⟨i,l,(bit_step _ _).mp v,q⟩
  have g := (bit_and _ _ _).mpr ⟨p,t⟩
  unfold bit at u
  rw [separate,Bool.and_eq_true,if_pos u,beq_iff_eq] at a
  rw [a.1] at g
  exact no_bit _ g

theorem unique_preimage {s j i k : ℕ} {A : Lines} (a : separate s A = true)
    (li : i < A.length) (lk : k < A.length)
    (u : bit s i) (v : bit s k) (p : bit (atRow A i) j) (q : bit (atRow A k) j) :
    i = k := by
  induction A generalizing s i k with
  | nil => exact False.elim (Nat.not_lt_zero i li)
  | cons x A ih =>
    cases i <;> cases k
    · rfl
    · exact (separate_head a u v (Nat.lt_of_succ_lt_succ lk) p q).elim
    · exact (separate_head a v u (Nat.lt_of_succ_lt_succ li) q p).elim
    · rw [separate,Bool.and_eq_true] at a
      exact congrArg Nat.succ (ih a.2 (Nat.lt_of_succ_lt_succ li) (Nat.lt_of_succ_lt_succ lk)
        ((bit_step _ _).mp u) ((bit_step _ _).mp v) p q)

end Sample

end
end WSA
