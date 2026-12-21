import WSA.Finite.Saturation
import WSA.Reverse
import WSA.Invisible

/-! Transpose the row statement and handle the substitute by a relation cover. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace FiveCuts

variable {Q : Type} {T : Tab Q} {x y : Q} {u v w e g : Word} {H L : List Word}

def dual (H : List Word) := H.reverse.map List.reverse

theorem rev_mem (h : g ∈ H) : g.reverse ∈ dual H :=
  List.mem_map.mpr ⟨g,List.mem_reverse.mpr h,rfl⟩

theorem dual_line (e : Word) (H : List Word) :
    (line e H).reverse = line e.reverse (dual H) := by
  induction H with
  | nil => rfl
  | cons g H ih =>
    rw [line,List.reverse_append,List.reverse_append,ih]
    have a : dual (g::H) = dual H ++ [g.reverse] := by simp [dual]
    rw [a,line_append,line,List.append_assoc]

theorem dual_three (H : List Word) : (three H).reverse = three (dual H) := by
  simp only [three,twice,turn,dual_line,List.reverse_nil]

theorem copies_end (w : Word) (n : ℕ) : copies w (n+1) = copies w n ++ w := by
  induction n with
  | zero => simp [copies_succ]
  | succ n ih =>
    rw [copies_succ w (n+1),ih,← List.append_assoc,← copies_succ,ih]

theorem rev_round (e g : Word) (n : ℕ) :
    (e ++ copies (g ++ e) n).reverse = e.reverse ++ copies (g.reverse ++ e.reverse) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [copies_end,← List.append_assoc,List.reverse_append,List.reverse_append,ih,copies_succ]
    simp only [List.append_assoc]

theorem dual_choice (e g : Word) (n : ℕ) :
    (choice n e g).reverse = choice n e.reverse g.reverse := rev_round e g _

theorem mirror : Path (revTab T) w.reverse y x ↔ Path T w x y := by
  rw [rev_path]
  rfl

theorem Stays.flip (h : Stays T x H) : Stays (revTab T) x (dual H) := by
  intro g a
  obtain ⟨w,m,rfl⟩ := List.mem_map.mp a
  exact mirror.mpr (h _ (List.mem_reverse.mp m))

def Covered (T : Tab Q) (w : Word) (H : List Word) :=
  ∀ i j, Path T w i j → ∃ g ∈ H, Path T g i j

theorem Covered.flip (h : Covered T w H) : Covered (revTab T) w.reverse (dual H) := by
  intro i j p
  obtain ⟨g,m,v⟩ := h j i (mirror.mp p)
  exact ⟨g.reverse,rev_mem m,mirror.mpr v⟩

variable [Fintype Q]

theorem replace_row (size : Fintype.card Q ≤ 3) (h : Stays T x H)
    (b : Covered T w H) (a : g ∈ H) (n : ℕ) (p : Path T (choice n (three H) w) x y) :
    Path T (choice n (three H) g) x y := by
  have f := stable_three size h
  have z : y ∈ endsAt T (three H) x := f.cover b n.factorial p
  change y ∈ endsAt T (three H ++ copies (g ++ three H) n.factorial) x
  rwa [f.choice a]

theorem replace_col (size : Fintype.card Q ≤ 3) (h : Stays T y H)
    (b : Covered T w H) (a : g ∈ H) (n : ℕ) (p : Path T (choice n (three H) w) x y) :
    Path T (choice n (three H) g) x y := by
  apply mirror.mp
  have z := mirror.mpr p
  rw [dual_choice,dual_three] at z ⊢
  exact replace_row size h.flip b.flip (rev_mem a) n z

end FiveCuts

end
end WSA
