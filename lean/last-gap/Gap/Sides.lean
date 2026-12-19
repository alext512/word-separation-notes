import Gap.Records

/-! Signed lists of report intervals and their actual counts. -/
namespace WordSeparation.Gap
open GapCore GapCore.Overlap
open scoped Classical
noncomputable section

abbrev Item := Bool × List Nat
def samples (x y : List Nat) : List Item :=
  (slices x).map (Prod.mk true) ++ (slices y).map (Prod.mk false)
def sign (o : Item) : Int := if o.1 then 1 else -1
def tally (x : List Nat) (P : List Nat → Prop) := (GapCore.select (slices x) P).length

variable {α β : Type} {x y : List Nat} {n N k s m e : Nat} {g q : Values}

theorem mem_sample {o : Item} (h : o ∈ samples x y) :
    o.2 ∈ slices x ∨ o.2 ∈ slices y := by
  rcases List.mem_append.mp h with u|u
  · obtain ⟨z,mz,rfl⟩ := List.mem_map.mp u
    exact .inl mz
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp u
  exact .inr mz

theorem samples_length (a : x.length ≤ n+1) (b : y.length ≤ n+1) :
    (samples x y).length ≤ 2*(n+1)^2 := by
  rw [samples,List.length_append,List.length_map,List.length_map,Nat.two_mul]
  exact Nat.add_le_add ((slices_length x).trans (Nat.pow_le_pow_left a 2))
    ((slices_length y).trans (Nat.pow_le_pow_left b 2))

theorem samples_small (a : x.length ≤ n+1) (b : y.length ≤ n+1) (le : 2*(n+1) ≤ 2^e) :
    (samples x y).length ≤ 2^(2*e) := by
  rw [Nat.two_mul e,Nat.pow_add]
  apply Nat.le_trans (samples_length a b)
  rw [Nat.pow_two,← Nat.mul_assoc]
  exact Nat.mul_le_mul le (by omega)

theorem score_append (x y : List α) (w : α → Int) (P : α → Prop) :
    score (x++y) w P = score x w P + score y w P := by
  induction x with
  | nil => simp
  | cons a xs ih => rw [List.cons_append,score_cons,score_cons,ih,Int.add_assoc]

theorem score_map (x : List α) (f : α → β) (w : β → Int) (P : β → Prop) :
    score (x.map f) w P = score x (fun a => w (f a)) (fun a => P (f a)) := by
  simp [score,Function.comp_def]

theorem score_neg (x : List α) (w : α → Int) (P : α → Prop) :
    score x (fun a => -w a) P = -score x w P := by
  induction x with
  | nil => simp
  | cons a x ih =>
    rw [score_cons,score_cons,ih]
    split <;> omega

theorem score_both (x y : List Nat) (w : List Nat → Int) (P : List Nat → Prop) :
    score (samples x y) (fun o => sign o * w o.2) (fun o => P o.2) =
      score (slices x) w P - score (slices y) w P := by
  rw [samples,score_append,score_map,score_map]
  simp [sign,score_neg,Int.sub_eq_add_neg]

theorem score_ones (xs : List α) (P : α → Prop) :
    score xs (fun _ => 1) P = ((GapCore.select xs P).length:Int) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [score_cons,select_cons,ih]
    split <;> simp
    omega

theorem different_counts (P : List Nat → Prop)
    (h : score (samples x y) sign (fun o => P o.2) ≠ 0) : tally x P ≠ tally y P := by
  have v := score_both x y (fun _ => 1) P
  simp only [Int.mul_one,score_ones] at v
  intro eq
  unfold tally at eq
  exact h (by rw [v,eq,Int.sub_self])

end
end WordSeparation.Gap
