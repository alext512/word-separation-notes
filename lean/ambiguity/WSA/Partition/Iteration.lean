import WSA.Partition.Compression

/-! V1 §10 in the printed order, including the final empty gap in each round. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Partition

open ReversalCore

def splice (E : List Word) : List Word → List Word
  | [] => E
  | g :: G => E ++ g :: splice E G

def tape (H : List Word) : ℕ → List Word
  | 0 => []
  | n+1 => splice (tape H n) (H ++ [[]])

def roundWord (H : List Word) (n : ℕ) := (tape H n).flatten

theorem splice_length (E G : List Word) :
    (splice E G).length + 1 = (G.length + 1) * (E.length + 1) := by
  induction G with
  | nil => simp [splice]
  | cons g G ih =>
    rw [splice,List.length_append,List.length_cons,List.length_cons,Nat.succ_mul,← ih]
    omega

theorem count (H : List Word) (n : ℕ) : (tape H n).length + 1 = (H.length + 2)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tape,splice_length,ih,List.length_append,pow_succ']
    rfl

theorem splice_flat (E G : List Word) : (splice E G).flatten = line E.flatten G := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    rw [splice, List.flatten_append, List.flatten_cons, ih, line, List.append_assoc]

theorem next (H : List Word) (n : ℕ) :
    roundWord H (n+1) = line (roundWord H n) (H ++ [[]]) :=
  splice_flat _ _

theorem same {H : List Word} {g : Word} : g ∈ H ++ [[]] ↔ g ∈ [] :: H := by
  simp [or_comm]

theorem made (H : List Word) (n : ℕ) :
    Made H (roundWord H n) ((H.length+2)^n) := by
  induction n with
  | zero => rw [pow_zero]; exact .nil _
  | succ n ih =>
    rw [next,pow_succ']
    have a := ih.line (G := H ++ [[]]) (fun _ m => same.mp m)
    rw [List.length_append] at a
    exact a

theorem chain (H : List Word) {i n : ℕ} (le : i ≤ n) :
    ChainOf H (roundWord H i) (roundWord H n) := by
  induction n,le using Nat.le_induction with
  | base => exact .refl _ _
  | succ n _ ih =>
    rw [next]
    exact ih.line fun _ m => same.mp m

theorem lemma_five (H : List Word) (n : ℕ) :
    (tape H n).length = (H.length+2)^n - 1 ∧
    Made H (roundWord H n) ((H.length+2)^n) ∧
    ∀ (Q : Type) [Fintype Q], Fintype.card Q ≤ n → ∀ T : Tab Q, EU T →
      ReturnOn T H (roundWord H n) := by
  refine ⟨by rw [← count, Nat.add_sub_cancel],made _ _,?_⟩
  intro Q f size T eu
  by_cases z : val T (roundWord H n) = 0
  · exact Or.inl z
  obtain ⟨i,lt,level⟩ := some_plateau (fun k => width (val T (roundWord H k)))
    ((width_le _).trans size) (width_pos z)
  obtain ⟨I,fi,c,U,V,h⟩ := factor (val T (roundWord H i))
  have a : Used U V := used (by rw [← h,c])
  have b : Bits (U*V) := by rw [← h]; exact eu _
  obtain ⟨bu,bv⟩ := a.bits b
  rw [next] at level
  have perm (g : Word) (m : g ∈ []::H) : PermMat (V*val T g*U) :=
    plateau eu h c level (same.mpr m)
  obtain ⟨R,r,eq⟩ := chain_perm h (chain H lt.le) perm
  refine Or.inr ⟨I,fi,c.le.trans (width_le _),U*R,V,bu.right_perm r,bv,eq,?_⟩
  intro g m
  rw [← Matrix.mul_assoc]
  exact (perm g m).mul r

end Partition

end
end WSA
