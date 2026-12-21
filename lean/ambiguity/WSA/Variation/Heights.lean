import WSA.Variation.Transient
import Mathlib.Algebra.Order.Ring.Abs

/-! Integrality and explicit size bounds for finite sums of path weights. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

structure Small (D : ℕ) (x : ℚ) : Prop where
  int : ∃ z : ℤ, (z : ℚ) = x
  le : |x| ≤ (D : ℚ)

def BoundedCol {Q : Type} (D : ℕ) (x : Col Q) := ∀ i, Small D (x i)

variable {D E : ℕ} {x y : ℚ} {Q : Type} {v : Col Q}

theorem Small.mono (h : Small D x) (t : D ≤ E) : Small E x :=
  ⟨h.int,h.le.trans (Nat.cast_le.mpr t)⟩

theorem Small.zero (D : ℕ) : Small D 0 := ⟨⟨0,by simp⟩,by simp⟩

theorem Small.one : Small 1 1 := ⟨⟨1,by simp⟩,by simp⟩

theorem Small.neg (h : Small D x) : Small D (-x) := by
  obtain ⟨⟨z,rfl⟩,g⟩ := h
  exact ⟨⟨-z,by simp⟩,by rwa [abs_neg]⟩

theorem Small.add (h : Small D x) (g : Small E y) : Small (D+E) (x+y) := by
  obtain ⟨a,rfl⟩ := h.int
  obtain ⟨b,rfl⟩ := g.int
  exact ⟨⟨a+b,by simp⟩,by rw [Nat.cast_add]; exact (abs_add_le _ _).trans (add_le_add h.le g.le)⟩

theorem Small.sub (h : Small D x) (g : Small E y) : Small (D+E) (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem Small.mul (h : Small D x) (g : Small E y) : Small (D*E) (x*y) := by
  obtain ⟨a,rfl⟩ := h.int
  obtain ⟨b,rfl⟩ := g.int
  exact ⟨⟨a*b,by simp⟩,by
    rw [abs_mul,Nat.cast_mul]
    exact mul_le_mul h.le g.le (abs_nonneg _) (Nat.cast_nonneg _)⟩

theorem Small.sum {I : Type} (S : Finset I) (f : I → ℚ) (h : ∀ i ∈ S, Small D (f i)) :
    Small (S.card*D) (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero _
  | @insert i S ni ih =>
    rw [Finset.sum_insert ni,Finset.card_insert_of_not_mem ni,Nat.succ_mul,Nat.add_comm]
    exact (h i (by simp)).add (ih (fun j m => h j (Finset.mem_insert_of_mem m)))

theorem Small.prod {I : Type} (S : Finset I) (f : I → ℚ) (h : ∀ i ∈ S, Small D (f i)) :
    Small (D^S.card) (∏ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.card_empty,pow_zero]; exact .one
  | @insert i S ni ih =>
    rw [Finset.prod_insert ni,Finset.card_insert_of_not_mem ni,pow_succ']
    exact (h i (by simp)).mul (ih (fun j m => h j (Finset.mem_insert_of_mem m)))

theorem Small.all {I : Type} [Fintype I] (f : I → ℚ) (h : ∀ i, Small D (f i)) :
    Small (Fintype.card I*D) (∑ i, f i) :=
  Small.sum Finset.univ f (fun i _ => h i)

theorem BoundedCol.mono (h : BoundedCol D v) (t : D ≤ E) : BoundedCol E v :=
  fun i => (h i).mono t

theorem Small.factor (h : Small D x) {n : ℕ} (a : n ≤ 1) : Small D ((n:ℚ)*x) := by
  rcases Nat.eq_zero_or_pos n with rfl|p
  · rw [Nat.cast_zero,zero_mul]; exact .zero _
  · rw [show n=1 by omega,Nat.cast_one,one_mul]; exact h

theorem Small.sq (h : Small D x) : x ≠ 0 → 1 ≤ x*x := by
  obtain ⟨a,rfl⟩ := h.int
  intro t
  have n : a ≠ 0 := by exact_mod_cast t
  have p := mul_self_pos.mpr n
  exact_mod_cast (show 1 ≤ a*a by omega)

variable [Fintype Q] {T : Tab Q} {q : ℕ}

theorem bounded_act (w : Word) (size : Fintype.card Q ≤ q)
    (b : ∀ i j, val T w i j ≤ 1) (h : BoundedCol D v) :
    BoundedCol (q*D) (act T w v) := by
  intro i
  exact (Small.all (fun j => (val T w i j : ℚ)*v j)
    (fun j => (h j).factor (b i j))).mono (Nat.mul_le_mul_right _ size)

theorem EU.bounded_act (e : EU T) (size : Fintype.card Q ≤ q) (w : Word)
    (h : BoundedCol D v) : BoundedCol (q*D) (act T w v) :=
  WSA.bounded_act w size (e w) h

end
end WSA
