import Returns.Code

/-! Numbered and arbitrary alphabets, with an explicit length budget. -/
namespace WordSeparation.Returns
open Finset
open ReversalCore

noncomputable section

def budget (n : ℕ) := n^(149040*lg n + 2248)
def multiplier (n : ℕ) := n^(149040*lg n + 2263)

variable {n : ℕ}

theorem enough (hn : 2 ≤ n) :
    (family (n^16)).card + n^34 ≤ (n^18)^2 := by
  have pos : 0 < n := by omega
  have a := family_size (n^16)
  have b : n^16 ≤ n^34 := Nat.pow_le_pow_right pos (by decide)
  have c := Nat.pow_pos (n := 34) pos
  have d : 4 ≤ n^2 := by simpa using Nat.pow_le_pow_left hn 2
  have h := Nat.mul_le_mul_left (n^34) d
  rw [← Nat.pow_mul,show 18*2=34+2 by decide,Nat.pow_add]
  omega

theorem states_card (n : ℕ) :
    Fintype.card (Memory n (n^16) × Memory n (n^16)) = n^34 := by
  simp only [Memory,Fintype.card_prod,Fintype.card_fin]
  rw [← Nat.pow_succ',← Nat.pow_add]

theorem cost_bound (hn : 2 ≤ n) :
    DFA.fullCost (n^18) (18*lg n) * n^16 ≤ budget n := by
  have k : 2 ≤ n^18 := le_trans (by decide : 2 ≤ 2^18) (Nat.pow_le_pow_left hn _)
  have h := Nat.mul_le_mul_right (n^16) (DFA.Cost.bound k (18*lg n))
  rw [← Nat.pow_mul,← Nat.pow_add] at h
  refine h.trans (Nat.pow_le_pow_right (by omega) ?_)
  omega

theorem code_word (hn : 2 ≤ n) :
    ∃ ys : List (Fin (n^16)), ys ≠ [] ∧ ys.length ≤ budget n ∧ CommonReturn n ys := by
  haveI : NeZero n := ⟨by omega⟩
  have d : n^18 ≤ 2^(18*lg n) := by
    rw [Nat.mul_comm,Nat.pow_mul]
    exact Nat.pow_le_pow_left (lg_ge n) _
  have real : ∃ w ∈ family (n^16), w ≠ [] :=
    ⟨_,token_mem (0 : Fin (n^16)),by simp [token]⟩
  obtain ⟨w,nz,b,len,safe⟩ := protected_return (Nat.pow_pos (by omega))
    (states_card n).le (enough hn) (mem_insert_self _ _) real (family_length _) d
  obtain ⟨ys,e,le⟩ := decoded b
  refine ⟨ys,?_,le.trans (len.trans (cost_bound hn)),via_code ?_⟩
  · intro h
    exact nz (by rw [e,h]; rfl)
  · rwa [← e]

theorem rename_return {A B : Type} {w : List A} (f : A → B) (hf : Function.Surjective f)
    (h : CommonReturn n w) : CommonReturn n (w.map f) := by
  intro t b
  obtain ⟨a,rfl⟩ := hf b
  have whole : run t (w.map f) = run (fun i => t (f i)) w := funext (run_map t f w)
  have one : run t (f a :: w.map f) = run (fun i => t (f i)) (a::w) := by
    funext x
    rw [run_cons,whole,run_cons]
  rw [whole,one]
  exact h _ _

theorem full_returns (hn : 2 ≤ n) (A : Type) (C : Cover A) (ne : Nonempty A)
    (size : C.size ≤ n^16) :
    ∃ W : List A, W ≠ [] ∧ W.length ≤ budget n ∧ CommonReturn n W := by
  obtain ⟨a⟩ := ne
  obtain ⟨f,onto⟩ := numbered C size a
  obtain ⟨ys,nz,le,h⟩ := code_word hn
  exact ⟨ys.map f,by simpa using nz,by simpa using le,rename_return f onto h⟩

theorem short_returns (hn : 2 ≤ n) : ShortReturns n (budget n) := by
  intro A C ne size
  obtain ⟨W,_,len,h⟩ := full_returns hn A C ne size
  exact ⟨W,len,h⟩

theorem budget_bound (hn : 2 ≤ n) :
    (2*budget n+1)*n^13 ≤ multiplier n := by
  have p : 0 < budget n := Nat.pow_pos (by omega)
  have q : 4 ≤ n^2 := by simpa using Nat.pow_le_pow_left hn 2
  have a := Nat.mul_le_mul_right (budget n) q
  refine (Nat.mul_le_mul_right (n^13)
    (show 2*budget n+1 ≤ n^2*budget n by omega)).trans ?_
  unfold budget multiplier
  rw [← Nat.pow_add,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem finite_transfer (hn : 2 ≤ n) {L : ℕ} (h : hS n * multiplier n ≤ L) :
    ∃ u v, Witness n (states n) L u v :=
  exact_length hn (short_returns hn) ((Nat.mul_le_mul_left _ (budget_bound hn)).trans h)

end
end WordSeparation.Returns
