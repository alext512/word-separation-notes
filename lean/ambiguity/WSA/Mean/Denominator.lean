import WSA.Mean.Determinant

/-! Every minor clears with at most one denominator per class of congruent rows. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Mean

open Matrix

def Whole (x : ℚ) := ∃ z : ℤ, (z : ℚ) = x

namespace Whole
variable {x y : ℚ} {m n : ℕ}

theorem int (a : ℤ) : Whole a := ⟨a,rfl⟩
theorem nat (a : ℕ) : Whole a := ⟨a,by simp⟩
theorem zero : Whole 0 := ⟨0,by simp⟩
theorem one : Whole 1 := ⟨1,by simp⟩

theorem mul (a : Whole x) (b : Whole y) : Whole (x*y) := by
  obtain ⟨r,rfl⟩ := a
  obtain ⟨s,rfl⟩ := b
  exact ⟨r*s,by simp⟩

theorem sub (a : Whole x) (b : Whole y) : Whole (x-y) := by
  obtain ⟨r,rfl⟩ := a
  obtain ⟨s,rfl⟩ := b
  exact ⟨r-s,by simp⟩

theorem increase (h : Whole ((m:ℚ)*x)) (u : m ∣ n) : Whole ((n:ℚ)*x) := by
  obtain ⟨s,rfl⟩ := u
  rw [Nat.cast_mul,mul_comm (m:ℚ),mul_assoc]
  exact (nat s).mul h

theorem lower (h : Whole x) (p : 0 < x) : 1 ≤ x := by
  obtain ⟨r,rfl⟩ := h
  have a : (0:ℤ) < r := by exact_mod_cast p
  exact_mod_cast (show (1:ℤ) ≤ r by omega)

theorem det {R : Type} [Fintype R] [DecidableEq R] {A : Matrix R R ℚ}
    (h : ∀ i j, Whole (A i j)) : Whole A.det := by
  unfold Whole at h
  choose z g using h
  refine ⟨(Matrix.of z).det,?_⟩
  rw [Int.cast_det]
  congr 1
  ext i j
  exact g i j

end Whole

variable {Q R : Type} [Fintype R] [DecidableEq R] {A : Matrix R R ℚ}

theorem whole_scale (S : Finset R) (d : R → ℕ)
    (out : ∀ i ∉ S, ∀ j, Whole (A i j))
    (inside : ∀ i ∈ S, ∀ j, Whole ((d i:ℚ) * A i j)) :
    Whole (((∏ i ∈ S, d i : ℕ) : ℚ) * A.det) := by
  have t : S = univ.filter (· ∈ S) := by ext; simp
  rw [Nat.cast_prod,t,prod_filter,← Matrix.det_mul_column]
  apply Whole.det
  intro i j
  rw [Matrix.of_apply]
  split
  · exact inside i (by assumption) j
  · rw [one_mul]; exact out i (by assumption) j

theorem whole_groups (L : Finset Q) (d : Q → ℕ) (tag : R → Q) (S : Finset R)
    (inL : ∀ i, tag i ∈ L) (out : ∀ i ∉ S, ∀ j, Whole (A i j))
    (inside : ∀ i ∈ S, ∀ j, Whole ((d (tag i):ℚ) * A i j))
    (cong : ∀ i ∈ S, ∀ j ∈ S, tag i = tag j → ∀ k, Whole (A i k - A j k)) :
    Whole (((∏ z ∈ L, d z : ℕ) : ℚ) * A.det) := by
  induction S using Finset.strongInductionOn generalizing A with
  | _ S ih =>
    by_cases h : ∀ i ∈ S, ∀ j ∈ S, tag i = tag j → i = j
    · have l : S.image tag ⊆ L := by
        intro z m
        obtain ⟨i,_,rfl⟩ := mem_image.mp m
        exact inL _
      have u := prod_dvd_prod_of_subset _ _ d l
      rw [prod_image h] at u
      exact (whole_scale S (fun i => d (tag i)) out inside).increase u
    push_neg at h
    obtain ⟨i,m,j,n,e,g⟩ := h
    rw [← Matrix.det_updateRow_add_smul_self A g (-1:ℚ)]
    refine ih (S.erase i) (erase_ssubset m) ?_ ?_ ?_
    · intro a a0 k
      by_cases t : a=i
      · subst a
        simpa [sub_eq_add_neg] using cong i m j n e k
      · rw [Matrix.updateRow_ne t]
        exact out a (fun z => a0 (mem_erase.mpr ⟨t,z⟩)) k
    · intro a ha k
      obtain ⟨t,u⟩ := mem_erase.mp ha
      rw [Matrix.updateRow_ne t]
      exact inside a u k
    · intro a ha b hb l k
      obtain ⟨t,u⟩ := mem_erase.mp ha
      obtain ⟨v,w⟩ := mem_erase.mp hb
      rw [Matrix.updateRow_ne t,Matrix.updateRow_ne v]
      exact cong a u b w l k

theorem Whole.den_dvd {x : ℚ} {m : ℕ} (h : Whole ((m:ℚ)*x)) : x.den ∣ m := by
  by_cases u : m=0
  · simp [u]
  obtain ⟨z,e⟩ := h
  have t := Rat.den_dvd z m
  have g : Rat.divInt z m = x := by
    rw [Rat.divInt_eq_div,Int.cast_natCast,div_eq_iff (by exact_mod_cast u),e,mul_comm]
  rw [g,Int.natCast_dvd_natCast] at t
  exact t

end Mean

end
end WSA
