import WSA.Finite.Bottleneck

/-! Every interchange of menu entries between complete rounds preserves the surviving row. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace FiveCuts

variable {Q : Type} {T : Tab Q} {x y : Q} {u v w e g : Word} {H L : List Word}

theorem line_contains_row (h : Stays T x H) (r : Path T e x x) {P : Set Q} (m : x ∈ P) :
    endsAt T e x ⊆ after T (line e H) P := by
  induction H generalizing P with
  | nil => exact low T e m
  | cons g H ih =>
    rw [line,after_append]
    exact ih (h.sub (by simp)) ⟨x,m,path_join r (h _ (by simp))⟩

theorem rising (h : Stays T x H) (r : Path T e x x) (m : g ∈ H)
    (t : after T (g++e) (endsAt T e x) = after T e Set.univ) :
    Fixed T x H (line e H) := by
  apply reset h (h.line r)
  obtain ⟨L,R,rfl⟩ := List.append_of_mem m
  obtain ⟨w,a⟩ := line_starts e R
  let V := line e L
  have up (P : Set Q) (b : x ∈ P) :
      after T (V ++ (g++e)) P = after T e Set.univ := by
    rw [after_append]
    apply Set.Subset.antisymm
    · rw [after_append]
      exact after_mono _ _ (Set.subset_univ _)
    · rw [← t]
      exact after_mono T _ (line_contains_row (h.sub (by simp : L ⊆ L ++ g::R)) r b)
  rw [line_append,a,← after_singleton]
  have j : line e L ++ g ++ (e ++ w) = V ++ (g ++ e) ++ w := by simp [V,List.append_assoc]
  rw [j,after_append,after_append _ _ _ {x},up _ (Set.mem_univ _),up _ (Set.mem_singleton _)]

variable [Fintype Q]

theorem stable_row (size : Fintype.card Q ≤ 3) (h : Stays T x H) :
    Fixed T x H (twice H) := by
  by_cases f : Fixed T x H (turn H)
  · exact f.pass
  have out : ∃ w ∈ H, ∃ y, Path T w x y ∧ x ≠ y := by
    by_contra! n
    apply f
    apply Fixed.pass
    apply Fixed.small
    intro w m
    rw [single_iff]
    intro y
    exact ⟨fun p => (n w m y p).symm,fun e => e.symm ▸ h w m⟩
  obtain ⟨w,m,y,j,d⟩ := out
  unfold Fixed at f
  push_neg at f
  obtain ⟨g,b,c⟩ := f
  apply rising h h.turn b
  rw [after_append] at c ⊢
  have u : x ∈ after T g (endsAt T (turn H) x) := ⟨x,h.turn,h _ b⟩
  exact (pair_range size h m j d u).resolve_left c

def three (H : List Word) := line (twice H) H

theorem stable_three (size : Fintype.card Q ≤ 3) (h : Stays T x H) :
    Fixed T x H (three H) := (stable_row size h).pass

omit [Fintype Q] in
theorem Fixed.choice (f : Fixed T x H e) (l : g ∈ H) (n : ℕ) :
    endsAt T (e ++ copies (g ++ e) n) x = endsAt T e x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [copies_succ,← List.append_assoc,ends_append,ends_append,f g l]
    rwa [← ends_append]

omit [Fintype Q] in
theorem Fixed.cover (f : Fixed T x H e)
    (b : ∀ i j, Path T w i j → ∃ g ∈ H, Path T g i j) (n : ℕ) :
    endsAt T (e ++ copies (w ++ e) n) x ⊆ endsAt T e x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [copies_succ,← List.append_assoc,ends_append]
    refine Set.Subset.trans (after_mono T _ ?_) (by rw [← ends_append]; exact ih)
    rw [ends_append]
    rintro z ⟨i,l,p⟩
    rw [path_append] at p
    obtain ⟨j,t,u⟩ := p
    obtain ⟨g,m,v⟩ := b i j t
    rw [← f g m]
    exact ⟨i,l,path_join v u⟩

end FiveCuts

end
end WSA
