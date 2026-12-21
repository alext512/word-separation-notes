import WSA.Variation.Draw
import Mathlib.Algebra.BigOperators.Intervals

/-! A common short draw. The last independent uniform tests consecutive powers. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Rotation

variable {q d i : ℕ} {f : ℕ → ℚ}

def wheel (d : ℕ) : Draw ℕ :=
  (Draw.uniform (Fin (d+1))).map Fin.val

theorem wheel_get (d i : ℕ) : (wheel d).Gets i ↔ i ≤ d :=
  ⟨by rintro ⟨j,rfl⟩; exact Nat.le_of_lt_succ (j : Fin (d+1)).isLt,
    fun h => ⟨(⟨i,Nat.lt_succ_of_le h⟩ : Fin (d+1)),rfl⟩⟩

theorem wheel_avg (d : ℕ) (f : ℕ → ℚ) :
    (wheel d).avg f = (∑ i ∈ Finset.range (d+1), f i) / ((d+1:ℕ) : ℚ) := by
  simp only [Draw.avg,wheel,Draw.map,Draw.uniform,Function.comp_apply,id,
    Fintype.card_fin,Fin.sum_univ_eq_sum_range]

def rolls : ℕ → Draw ℕ
  | 0 => Draw.certain 0
  | q+1 => (rolls q).zip (wheel q) (· + ·)

def sample (q : ℕ) := (rolls q).zip (wheel q) (· + ·)

theorem rolls_zero (q : ℕ) : (rolls q).Gets 0 := by
  induction q with
  | zero => exact ⟨(),rfl⟩
  | succ q ih =>
    obtain ⟨i,e⟩ := ih
    obtain ⟨j,h⟩ := (wheel_get q 0).mpr (Nat.zero_le _)
    exact ⟨(i,j),congrArg₂ Nat.add e h⟩

theorem sample_zero (q : ℕ) : (sample q).Gets 0 := rolls_zero (q+1)

theorem rolls_size {a : ℕ} (h : (rolls q).Gets a) : a ≤ q^2 := by
  induction q generalizing a with
  | zero =>
    obtain ⟨i,rfl⟩ := h
    exact Nat.zero_le _
  | succ q ih =>
    rw [rolls] at h
    obtain ⟨⟨i,j⟩,rfl⟩ := h
    change (rolls q).pick i + (wheel q).pick j ≤ _
    have a := ih ((rolls q).gets i)
    have b := (wheel_get q _).mp ((wheel q).gets j)
    nlinarith

theorem sample_size {a : ℕ} (h : (sample q).Gets a) : a ≤ (q+1)^2 :=
  rolls_size (q := q+1) h

theorem sum_shift (t : ∀ i, f (i+d) = f i) (a : ℕ) :
    ∑ i ∈ Finset.range d, f (a+i) = ∑ i ∈ Finset.range d, f i := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := Finset.sum_range_succ' (fun i => f (a+i)) d
    rw [Finset.sum_range_succ,ih,t] at h
    simp only [Nat.succ_add,← Nat.add_assoc] at *
    exact add_right_cancel h.symm

theorem rolls_avg (p : 0 < d) (l : d ≤ q) (t : ∀ i, f (i+d) = f i) :
    (rolls q).avg f = (∑ i ∈ Finset.range d, f i) / (d:ℚ) := by
  induction q generalizing f with
  | zero => omega
  | succ q ih =>
    rw [rolls]
    by_cases h : d=q+1
    · subst d
      rw [Draw.avg_zip]
      have a (x) : (wheel q).avg (fun i => f (x+i)) =
          (∑ i ∈ Finset.range (q+1), f i) / ((q+1:ℕ):ℚ) := by
        rw [wheel_avg,sum_shift t]
      simp_rw [a,Draw.avg_const]
    · have comm : (rolls q).avg (fun x => (wheel q).avg (fun y => f (x+y))) =
          (wheel q).avg (fun y => (rolls q).avg (fun x => f (x+y))) := by
        unfold Draw.avg
        simp only [← Finset.sum_div]
        rw [Finset.sum_comm,← div_mul_eq_div_div,← div_mul_eq_div_div,mul_comm]
      rw [Draw.avg_zip,comm]
      have a (y : ℕ) : (rolls q).avg (fun x => f (x+y)) =
          (∑ i ∈ Finset.range d, f i) / (d:ℚ) := by
        rw [ih (by omega) (by intro i; rw [Nat.add_right_comm,t])]
        simp_rw [Nat.add_comm _ y,sum_shift t]
      simp_rw [a,Draw.avg_const]

theorem sample_avg (p : 0 < d) (l : d ≤ q) (t : ∀ i, f (i+d) = f i) :
    (sample q).avg f = (∑ i ∈ Finset.range d, f i) / (d:ℚ) :=
  rolls_avg p (Nat.le_succ_of_le l) t

/-- A loss on some exponent in every consecutive window of size q+1. -/
theorem sample_hit {c : ℚ} (nonneg : ∀ i, 0 ≤ f i)
    (witness : ∀ a : ℕ, ∃ i ≤ q, c ≤ f (a+i)) :
    c ≤ ((q+1:ℕ):ℚ) * (sample q).avg f := by
  rw [sample,Draw.avg_zip,← Draw.avg_smul]
  apply Draw.le_avg
  intro a _
  obtain ⟨i,h,e⟩ := witness a
  have t := Draw.hit (D := wheel q) (f := fun i => f (a+i)) (fun _ _ => nonneg _)
    ((wheel_get _ _).mpr h)
  simpa only [wheel,Draw.map,Draw.uniform,Fintype.card_fin] using e.trans t

end Rotation

end
end WSA
