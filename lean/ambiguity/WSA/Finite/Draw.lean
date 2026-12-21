import WSA.Finite.Exponents
import WSA.Moment.Descent

/-! The printed word is in the support of the prescribed product of independent draws. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Sample

open Rotation

theorem rolls_cover (n i : ℕ) (u : 2*i+n ≤ n^2) : (rolls n).Gets i := by
  induction n generalizing i with
  | zero =>
    have e : i = 0 := by norm_num at u; omega
    rw [e]
    exact rolls_zero _
  | succ n ih =>
    have t : 2*(i-n)+n ≤ n^2 := by
      by_cases a : n ≤ i
      · nlinarith [Nat.sub_add_cancel a]
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge a)]
        nlinarith [Nat.le_self_pow (show 2 ≠ 0 by decide) n]
    obtain ⟨x,g⟩ := ih _ t
    obtain ⟨y,h⟩ := (wheel_get _ _).mpr (min_le_right i n)
    rw [rolls]
    exact ⟨(x,y),(congrArg₂ Nat.add g h).trans (show i-n+min i n = i by omega)⟩

theorem plays (D : Draw Word) (l : List ℕ) (u : ∀ i ∈ l, D.Gets (turn i)) :
    (trials D l.length).Gets (Sample.word l) := by
  induction l with
  | nil => exact ⟨(),rfl⟩
  | cons i l ih =>
    obtain ⟨x,h⟩ := u i (by simp)
    obtain ⟨y,g⟩ := ih fun j m => u j (List.mem_cons_of_mem _ m)
    rw [List.length_cons,trials,Sample.word,List.flatMap_cons]
    exact ⟨(x,y),congrArg₂ (· ++ ·) h g⟩

theorem reachable (l : List ℕ) (u : ∀ i ∈ l, 2*i+196 ≤ 196^2) :
    (trials (Mean.law 14) l.length).Gets (Sample.word l) := by
  apply plays
  intro i m
  rw [Mean.law,Moment.sample_eq (by decide : 2 ≤ 14)]
  obtain ⟨x,h⟩ := rolls_cover 196 i (u i m)
  exact ⟨x,congrArg turn h⟩

theorem published :
    exponents.length = 78 ∧ (Sample.word exponents).length = 742147 ∧
    (trials (Mean.law 14) 78).Gets (Sample.word exponents) := by
  have a : exponents.length = 78 := by decide +kernel
  have b : exponents.all (fun i => decide (2*i+196 ≤ 196^2)) = true := by decide +kernel
  simp only [List.all_eq_true,decide_eq_true_eq] at b
  refine ⟨a,?_,a ▸ reachable exponents b⟩
  rw [word_length]
  decide +kernel

end Sample

end
end WSA
