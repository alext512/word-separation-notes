import Returns.Marked

/-! Contract simultaneous widths on every binary table. -/
namespace WordSeparation.Returns
open DFA Finset
open scoped Classical

variable {E : Type} [Fintype E] [Nonempty E]
variable {S A : Finset Word} {k m L : ℕ}

def Compiled (S A : Finset Word) := ∀ w ∈ A, Built (acts S) w

theorem reuse {u : Word} (ok : Compiled S A) (b : Built (acts A) u) :
    Built (acts S) u := by
  induction b with
  | nil => exact .nil
  | letter h => exact ok _ h
  | cat _ _ ha hb => exact .cat ha hb

theorem shrink (hk : 0 < k) (hm : S.card + m ≤ k) (he : Fintype.card E ≤ m)
    (base : [] ∈ S) (r : ℕ) {R : Word}
    (protect : Protect S R A) (comp : Compiled S A)
    (count : A.card ≤ capacity k) (len : Short A L)
    (width : ∀ t : Table E, Width (Graph t A) (2^r)) :
    ∃ (T : Word) (D : Finset Word), Protect S T D ∧ Compiled S D ∧
      D.card ≤ capacity k ∧ Short D (level k ^ r * L) ∧
      ∀ t : Table E, Complete (Graph t D) := by
  induction r generalizing A R L with
  | zero =>
    refine ⟨R,A,protect,comp,count,by simpa using len,fun t => ?_⟩
    exact Width.complete (by simpa using width t)
  | succ r ih =>
    have small : m ≤ k := by omega
    obtain ⟨V,l,over,works⟩ :=
      local_lists hk (he.trans small) ⟨_,protect [] base⟩ count len
    have piece := inserts protect (fun w h => (over w h).1) m
    let B := advance S R V m
    have sub : Compiled S B := fun w hw => reuse comp (piece.expand w hw)
    have sh : Short B (level k * L) := by
      have b := short protect len (fun w h => (over w h).2) small
      rw [l] at b
      unfold level
      rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc (2*k+1),
        Nat.mul_assoc (listSize k)]
      exact b
    have next (t : Table E) : Width (Graph t B) (2^r) := by
      obtain ⟨_,test⟩ := works t
      obtain ⟨_,bridge⟩ := insert_bridge (repeats_of_card he) piece test
      have now := width t
      rw [pow_succ'] at now
      exact now.half (Nat.pow_pos (by decide)) bridge
    rw [pow_succ,mul_assoc]
    exact ih (advance_preserves S R V m) sub (size hk hm l) sh next

theorem finish_alphabet (hk : 0 < k) (hm : S.card + m ≤ k)
    (he : Fintype.card E ≤ m) (base : [] ∈ S) (len : Short S L)
    {r : ℕ} (depth : m ≤ 2^r) :
    ∃ R A, Protect S R A ∧ Compiled S A ∧ A.card ≤ capacityPlus k ∧
      Short A (level k ^ r * L) ∧ ∀ t : Table E, Full t A := by
  have count : S.card ≤ capacity k := le_trans (by omega : S.card ≤ k) (start_size hk)
  have st : Protect S [] S := fun w h => by simpa using h
  have cc : Compiled S S := fun _ h => .letter h
  obtain ⟨R,D,h,c,n,b,done⟩ := shrink hk hm he base r st cc count len
    (fun t => initial_width (he.trans depth) _)
  refine ⟨R,insert [] D,fun _ ha => mem_insert_of_mem (h _ ha),?_,
    (card_insert_le _ _).trans (Nat.add_le_add_right n 1),?_,fun t => idle_full (done t)⟩
  · intro w hw
    rcases mem_insert.mp hw with rfl|a
    · exact .nil
    · exact c _ a
  · intro w hw
    rcases mem_insert.mp hw with rfl|a
    · exact Nat.zero_le _
    · exact b _ a

end WordSeparation.Returns
