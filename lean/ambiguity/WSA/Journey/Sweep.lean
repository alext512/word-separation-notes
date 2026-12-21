import WSA.Journey.Growth

/-! Spelling the printed sequences of four-site operations and checking all working indices. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Journey

open Transport

variable {q k n j b : ℕ} {S R : Set ℕ} {L : List ℕ}

/-- A fixed binary spelling, used at every occurrence of the same local operation. -/
def tile (q j : ℕ) : Word :=
  if d : 6 ≤ q ∧ j+3 < q then (Transport.local_word d.1 d.2).choose else []

theorem tile_spec (h : 6 ≤ q) (l : j+3 < q) :
    (tile q j).length = q+6 ∧ Path (binaryTable q) (tile q j) = cell j := by
  rw [tile,dif_pos (show 6 ≤ q ∧ j+3 < q from ⟨h,l⟩)]
  exact (Transport.local_word h l).choose_spec

def spell (q : ℕ) : List ℕ → Word
  | [] => []
  | i::is => tile q i ++ spell q is

def effect : List ℕ → Set ℕ → Set ℕ
  | [], S => S
  | i::is, S => effect is (image (cell i) S)

def Fits (k : ℕ) (L : List ℕ) : Prop := ∀ j ∈ L, j+3 < k

theorem spell_spec (hq : 6 ≤ q) (h : k ≤ q) (l : Fits k L) :
    (spell q L).length = L.length * (q+6) ∧ Pins (binaryTable q) k (spell q L) ∧
    ∀ S, after (binaryTable q) (spell q L) S = effect L S := by
  induction L with
  | nil => exact ⟨by simp [spell],.nil _ _,fun S => by rw [spell,after_nil,effect]⟩
  | cons j L ih =>
    obtain ⟨a,p,e⟩ := ih (fun i m => l i (List.mem_cons_of_mem _ m))
    have hj := l j (List.mem_cons_self)
    obtain ⟨b,t⟩ := tile_spec hq (lt_of_lt_of_le hj h)
    refine ⟨?_,(local_pins t hj).cat p,?_⟩
    · rw [spell,List.length_append,List.length_cons,a,b,Nat.succ_mul,add_comm]
    · intro S
      rw [spell,after_append,e,effect,after,t]

theorem spell_append (q : ℕ) (A B : List ℕ) :
    spell q (A++B) = spell q A ++ spell q B := by
  induction A with
  | nil => rfl
  | cons i A ih => simp only [List.cons_append,spell,ih,List.append_assoc]

theorem effect_append (A B : List ℕ) (S : Set ℕ) :
    effect (A++B) S = effect B (effect A S) := by
  induction A generalizing S with
  | nil => rfl
  | cons i A ih => rw [List.cons_append,effect,ih,effect]

def sweep (b : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => (b+2*n) :: sweep b n

theorem length_sweep (b n : ℕ) : (sweep b n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sweep,List.length_cons,ih]

theorem mem_sweep (j : ℕ) : j ∈ sweep b n ↔ b ≤ j ∧ j < b+2*n ∧ j%2 = b%2 := by
  induction n with
  | zero => simp [sweep]; omega
  | succ n ih =>
    rw [sweep,List.mem_cons,ih]
    omega

theorem fits_sweep (e : b + 2*n + 1 < k) : Fits k (sweep b n) := by
  intro i hi
  rw [mem_sweep] at hi
  omega

theorem sweep_effect (A : ℕ → Set ℕ) (step : ∀ i < n,
    image (cell (b+2*i)) (A (i+1)) = A i) :
    effect (sweep b n) (A n) = A 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sweep,effect,step n (by omega)]
    exact ih fun i m => step i (by omega)

end Journey

end
end WSA
