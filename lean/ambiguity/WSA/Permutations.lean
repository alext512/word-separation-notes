import WSA.Walks
import Mathlib.Data.Nat.Factorial.Basic

/-!
For a natural-number table whose powers stay zero-one, nonempty rows
and columns force a permutation by counting the total surviving paths.
-/
namespace WSA
open ReversalCore
open scoped Classical
noncomputable section

variable {Q I J : Type} [Fintype Q] [Fintype I] [Fintype J] {A B : Mat Q}

def Bits (A : Matrix I J ℕ) := ∀ i j, A i j ≤ 1

def row (A : Matrix I J ℕ) (i : I) := ∑ j, A i j
def col (A : Matrix I J ℕ) (j : J) := ∑ i, A i j
def mass (A : Matrix I J ℕ) := ∑ i, row A i

def Full (A : Mat Q) : Prop := (∀ i, 0 < row A i) ∧ (∀ j, 0 < col A j)
def PermMat (A : Mat Q) : Prop := (∀ i, row A i = 1) ∧ (∀ j, col A j = 1)

theorem mass_col (A : Matrix I J ℕ) : mass A = ∑ j, col A j := by
  unfold mass row col
  exact Finset.sum_comm

omit [Fintype I] in
theorem row_mul (U : Matrix I J ℕ) (V : Matrix J Q ℕ) (i : I) :
    row (U * V) i = ∑ k, U i k * row V k := by
  simp only [row,Matrix.mul_apply,Finset.mul_sum]
  exact Finset.sum_comm

omit [Fintype Q] in
theorem col_mul (U : Matrix I J ℕ) (V : Matrix J Q ℕ) (j : Q) :
    col (U * V) j = ∑ k, col U k * V k j := by
  simp only [col,Matrix.mul_apply,Finset.sum_mul]
  exact Finset.sum_comm

theorem mass_mul (A B : Mat Q) : mass (A * B) = ∑ k, col A k * row B k := by
  simp only [mass,row_mul,col,Finset.sum_mul]
  exact Finset.sum_comm

theorem mass_bound (h : Bits A) : mass A ≤ Fintype.card Q ^ 2 := by
  calc
    _ ≤ ∑ _ : Q, ∑ _ : Q, (1 : ℕ) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = _ := by simp [pow_two]

theorem PermMat.one : PermMat (1 : Mat Q) := by
  constructor <;> intro i <;> simp [row,col,Matrix.one_apply]

theorem PermMat.mul (h : PermMat A) (g : PermMat B) : PermMat (A*B) := by
  constructor
  · intro i
    rw [row_mul]
    simpa only [g.1,mul_one] using h.1 i
  · intro j
    rw [col_mul]
    simpa only [h.2,one_mul] using g.2 j

theorem PermMat.full (h : PermMat A) : Full A :=
  ⟨fun i => by rw [h.1]; decide,fun j => by rw [h.2]; decide⟩

theorem Full.col_pow (h : Full A) (n : ℕ) (j : Q) : 0 < col (A^n) j := by
  induction n generalizing j with
  | zero => rw [pow_zero]; exact PermMat.one.full.2 _
  | succ n ih =>
    rw [pow_succ,col_mul,sum_pos]
    obtain ⟨k,e⟩ := sum_pos.mp (h.2 j)
    exact ⟨k,Nat.mul_pos (ih _) e⟩

theorem Full.perm (h : Full A) (bits : ∀ n : ℕ, Bits (A^n)) : PermMat A := by
  have r : ∀ i, row A i = 1 := by
    intro i
    by_contra he
    have big : 1 < row A i := by have := h.1 i; omega
    have growth (n : ℕ) : mass (A^n) < mass (A^(n+1)) := by
      rw [pow_succ,mass_mul,mass_col]
      apply Finset.sum_lt_sum
      · intro j _
        exact Nat.le_mul_of_pos_right _ (h.1 _)
      · refine ⟨i,Finset.mem_univ _,?_⟩
        simpa using Nat.mul_lt_mul_of_pos_left big (h.col_pow n i)
    have low (n : ℕ) : n ≤ mass (A^n) := by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih => exact lt_of_le_of_lt ih (growth n)
    exact (Nat.not_succ_le_self (Fintype.card Q ^ 2))
      ((low _).trans (mass_bound (bits (Fintype.card Q ^ 2 + 1))))
  refine ⟨r,?_⟩
  intro j
  by_contra he
  have big : 1 < col A j := by have := h.2 j; omega
  have total : (∑ _ : Q, (1 : ℕ)) < ∑ k, col A k :=
    Finset.sum_lt_sum (fun i _ => h.2 i) ⟨j,Finset.mem_univ _,big⟩
  rw [← mass_col,mass] at total
  simp only [r,lt_self_iff_false] at total

theorem single_one {f : Q → ℕ} (h : ∑ i, f i = 1) {i : Q} (hi : 0 < f i) (j : Q) :
    f j = if i = j then 1 else 0 := by
  by_cases e : i = j
  · subst j
    have u := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [if_pos rfl]
    omega
  · have u := Finset.add_le_sum (f := f) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i) (Finset.mem_univ j) e
    rw [if_neg e]
    omega

theorem PermMat.realize (h : PermMat A) :
    ∃ f : Q → Q, Function.Bijective f ∧ ∀ i j, A i j = if f i = j then 1 else 0 := by
  choose f hf using fun i => sum_pos.mp (show 0 < ∑ j, A i j from h.full.1 i)
  have exactRow (i j : Q) := single_one (f := fun z => A i z) (h.1 i) (hf i) j
  have inj : Function.Injective f := by
    intro i j e
    have x := single_one (f := fun z => A z (f i)) (h.2 (f i)) (hf i) j
    by_contra ne
    rw [if_neg ne] at x
    have z := hf j
    rw [← e,x] at z
    exact (Nat.lt_irrefl _) z
  exact ⟨f,(Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩,exactRow⟩

theorem PermMat.bits (h : PermMat A) : Bits A := by
  intro i j
  exact (Finset.single_le_sum (f := fun k => A i k) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)).trans (h.1 i).le

theorem PermMat.factorial (h : PermMat A) {n : ℕ} (size : Fintype.card Q ≤ n) :
    A ^ n.factorial = 1 := by
  obtain ⟨f,bij,form⟩ := h.realize
  have pw (m : ℕ) (i j : Q) :
      (A^m) i j = if ReversalCore.iterate f m i = j then 1 else 0 := by
    induction m generalizing i j with
    | zero => simp [Matrix.one_apply,ReversalCore.iterate]
    | succ m ih =>
      rw [pow_succ,Matrix.mul_apply]
      simp only [ih,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
      exact form _ _
  obtain ⟨C,c⟩ := asCover Q
  ext i j
  obtain ⟨k,pos,le,e⟩ := period C bij.1 i
  have div := Nat.dvd_factorial pos (le.trans (c.le.trans size))
  rw [pw,iterate_multiple e div,Matrix.one_apply]

end
end WSA
