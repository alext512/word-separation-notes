import WSA.Mean.Survival

/-! The auxiliary uniform distribution on powers of a fixed permutation. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Mean

open Matrix Function ReversalCore Rotation
variable {Q : Type} [Fintype Q] [DecidableEq Q] {T : Tab Q} {P : Perm Q}

def byOrder (P : Perm Q) : Draw Word := (wheel (orderOf P - 1)).map turn

theorem byOrder_mean (s : Spins T P) : mix T (byOrder P) = step T P := by
  let m := orderOf P + Fintype.card Q
  have pos := orderOf_pos P
  apply Matrix.ext_of_mulVec_single
  intro j
  funext i
  rw [mix_apply,byOrder,Draw.avg_map,wheel_avg,Nat.sub_add_cancel pos,
    action s (show Fintype.card Q ≤ m by unfold m; omega),driftMean]
  symm
  apply Rotation.sample_avg pos (show orderOf P ≤ m by unfold m; omega)
  intro k
  simp only [s.turn,Module.End.mul_apply,shift_power_apply,← Perm.coe_pow,
    pow_add,pow_orderOf_eq_one,mul_one,Perm.one_apply]

theorem reduce_turn (s : Spins T P) (k : ℕ) :
    wordMatrix T (turn (k % orderOf P)) = wordMatrix T (turn k) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  funext i
  simp only [word_apply,s.turn,Module.End.mul_apply,shift_power_apply,
    ← Perm.coe_pow,pow_mod_orderOf]

omit [DecidableEq Q] in
theorem at_order (P : Perm Q) (k : ℕ) : (byOrder P).Gets (turn (k % orderOf P)) := by
  have l := Nat.mod_lt k (orderOf_pos P)
  obtain ⟨i,e⟩ := (wheel_get (orderOf P - 1) (k % orderOf P)).mpr (by omega)
  exact ⟨i,congrArg turn e⟩

theorem split_b (w : Word) : ∃ k ks, w ++ [true] = word (k :: ks) := by
  induction w with
  | nil => exact ⟨0,[],rfl⟩
  | cons c w ih =>
    obtain ⟨k,ks,e⟩ := ih
    cases c with
    | false =>
      refine ⟨k+1,ks,?_⟩
      rw [List.cons_append,e,word,word]
      simp only [turn,List.replicate_succ,List.cons_append]
    | true =>
      refine ⟨0,k::ks,?_⟩
      rw [List.cons_append,e]
      rfl

theorem draw_steps (s : Spins T P) (ks : List ℕ) :
    ∃ v, (trials (byOrder P) ks.length).Gets v ∧ wordMatrix T v = wordMatrix T (word ks) := by
  induction ks with
  | nil => exact ⟨[],⟨(),rfl⟩,rfl⟩
  | cons k ks ih =>
    obtain ⟨w,⟨i,rfl⟩,a⟩ := ih
    obtain ⟨j,e⟩ := at_order P k
    refine ⟨_,⟨(j,i),rfl⟩,?_⟩
    change wordMatrix T ((byOrder P).pick j ++ (trials _ ks.length).pick i) = _
    rw [e,word,word_cat,word_cat,reduce_turn s,a]

theorem draw_killing (s : Spins T P) (kill : ¬ CompletePaths T) :
    ∃ n, 0 < n ∧ ∃ v, (trials (byOrder P) n).Gets v ∧ live T v = 0 := by
  obtain ⟨w,none⟩ := not_forall.mp kill
  obtain ⟨k,ks,d⟩ := split_b w
  obtain ⟨v,a,b⟩ := draw_steps s (k::ks)
  rw [← d] at b
  refine ⟨_,Nat.succ_pos _,v,a,?_⟩
  have z : live T w = 0 := if_neg none
  have q : live T (w ++ [true]) = 0 :=
    (drop_suffix _ _ _).trans_eq z |>.antisymm (live_nonneg _ _)
  apply if_neg
  rintro ⟨i,j,h⟩
  have h' := (support _ _ _ _).mpr h
  have e := congrArg (fun M => M i j) b
  change (val T v i j : ℚ) = (val T (w ++ [true]) i j : ℚ) at e
  have r := (support _ _ _ _).mp (show 0 < val T (w++[true]) i j by
    rwa [← (show val T v i j = val T (w++[true]) i j by exact_mod_cast e)])
  rw [live,if_pos (show ∃ x y, Path T (w++[true]) x y from ⟨i,j,r⟩)] at q
  exact one_ne_zero q

end Mean

end
end WSA
