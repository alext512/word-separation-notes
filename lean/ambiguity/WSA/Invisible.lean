import WSA.Gaps
import WSA.Triangular
import WSA.Lift
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Nat.Choose.Basic

/-! Lemma 6, the simultaneous invisible choice. -/
namespace WSA
open ReversalCore
open scoped Classical
noncomputable section

variable {Q : Type} {T : Tab Q} {B G e w : Word} {m n : ℕ}

def Cuts.family (C : Cuts B m) (G : Word) : List Word :=
  G :: (Finset.univ : Finset (Fin m)).toList.flatMap fun j =>
    (Finset.Iio j).toList.map fun i => C.skip i j

theorem Cuts.mem_family (C : Cuts B m) : w ∈ C.family G ↔
    w = G ∨ ∃ i j, i < j ∧ C.skip i j = w := by
  simp only [family,List.mem_cons,List.mem_flatMap,Finset.mem_toList,Finset.mem_univ,true_and,
    List.mem_map,Finset.mem_Iio]
  exact or_congr_right exists_comm

theorem Cuts.length_family (C : Cuts B m) (G : Word) :
    (C.family G).length = m.choose 2 + 1 := by
  simp only [family,List.length_cons,List.length_flatMap,Finset.sum_map_toList,
    Function.comp_apply,List.length_map,Finset.length_toList,Fin.card_Iio]
  rw [Finset.sum_fin_eq_sum_range,Nat.choose_two_right,← Finset.sum_range_id]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [dif_pos (Finset.mem_range.mp hi)]

theorem Cuts.length_skip (C : Cuts B m) (i j : Fin m) :
    (C.skip i j).length ≤ 2*B.length := by
  have a := congrArg List.length (C.split i)
  have b := congrArg List.length (C.split j)
  rw [List.length_append] at a b
  rw [skip,List.length_append]
  omega

theorem Cuts.length_mem (C : Cuts B m) (a : Balanced G B) (h : w ∈ C.family G) :
    w.length ≤ 2*B.length := by
  rcases C.mem_family.mp h with rfl|⟨i,j,_,rfl⟩
  · have := a.len
    omega
  · exact C.length_skip _ _

def choice (n : ℕ) (e g : Word) := e ++ copies (g ++ e) n.factorial

theorem len_choice (n : ℕ) (e g : Word) :
    (choice n e g).length = e.length + n.factorial*(g.length+e.length) := by
  simp only [choice,List.length_append,len_copies]

theorem Balanced.choice (a : Balanced G B) (n : ℕ) (e : Word) :
    Balanced (WSA.choice n e G) (WSA.choice n e B) :=
  (Balanced.refl e).cat ((a.cat (.refl e)).repeat _)

theorem Cuts.choice_eq [Fintype Q] (C : Cuts B m)
    (room : n+1 < m) (size : Fintype.card Q ≤ n)
    (ret : ReturnOn T (C.family G) e) :
    val T (choice n e G) = val T e ∧ val T (choice n e B) = val T e := by
  rcases ret with z|⟨I,fi,small,U,V,_,_,fac,perm⟩
  · simp [choice,val_append,z]
  have restored : PermMat (V * val T B * U) := by
    refine C.permutation (lt_of_le_of_lt (Nat.add_le_add_right size 1) room) ?_
    intro i j h
    exact perm _ (List.mem_cons_of_mem _ (C.mem_family.mpr (.inr ⟨i,j,h,rfl⟩)))
  have good := perm G (by simp [family])
  have le := small.trans size
  simp only [choice,val_power_gap fac,good.factorial le,restored.factorial le,
    Matrix.mul_one,fac,true_and]

/-- The gap word is exposed as part of the result, so the small machine
can use the same return without any further choice of a gap. -/
theorem Cuts.invisible (C : Cuts B m) (G : Word) (room : n+1 < m) :
    ∃ e, Made (C.family G) e ((m.choose 2+3)^n) ∧
      AgreeEU n (choice n e G) e ∧ AgreeEU n (choice n e B) e ∧
      AgreeEU n (choice n e G) (choice n e B) := by
  obtain ⟨e,made,ret⟩ := simultaneous_return (C.family G) n
  rw [C.length_family] at made
  have eqs (Q : Type) [Fintype Q] (size : Fintype.card Q ≤ n) (T : Tab Q) (h : EU T) :=
    C.choice_eq room size (ret Q size T h)
  exact ⟨e,made,fun Q _ le T h => (eqs Q le T h).1,
    fun Q _ le T h => (eqs Q le T h).2,
    fun Q _ le T h => (eqs Q le T h).1.trans (eqs Q le T h).2.symm⟩

def choiceCost (m n l : ℕ) : ℕ :=
  let t := (m.choose 2 + 3)^n * (2*l)
  t + n.factorial*(l+t)

theorem Cuts.choice_cost (C : Cuts B m) (same : Balanced G B)
    (built : Made (C.family G) e ((m.choose 2+3)^n)) :
    (choice n e G).length ≤ choiceCost m n B.length := by
  have h := built.length (fun _ z => C.length_mem same z)
  rw [len_choice,same.len]
  exact Nat.add_le_add h (Nat.mul_le_mul_left _ (Nat.add_le_add_left h _))

end
end WSA
