import WSA.Width

/-! V1 §10. Rectangle partitions and ordinary products over the natural numbers. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Partition

variable {Q I : Type} {A : Mat Q}

/-- A disjoint cover of exactly the ones by nonempty Cartesian products. -/
structure Boxes (A : Mat Q) (L R : I → Set Q) : Prop where
  left : ∀ k, (L k).Nonempty
  right : ∀ k, (R k).Nonempty
  cover : ∀ i j, A i j = 1 ↔ ∃ k, i ∈ L k ∧ j ∈ R k
  disjoint : ∀ i j k l, i ∈ L k → j ∈ R k → i ∈ L l → j ∈ R l → k = l

def Count (A : Mat Q) (n : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I = n ∧ ∃ L R : I → Set Q, Boxes A L R

def BinaryFac (A : Mat Q) (n : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I = n ∧
    ∃ (U : Matrix Q I ℕ) (V : Matrix I Q ℕ), Bits U ∧ Bits V ∧ A = U * V

variable [Fintype I] {U : Matrix Q I ℕ} {V : Matrix I Q ℕ}

theorem rectangles (u : Used U V) (b : Bits (U * V)) :
    Boxes (U * V) (fun k => {i | 0 < U i k}) (fun k => {j | 0 < V k j}) := by
  refine ⟨u.left, u.right, ?_, ?_⟩
  · intro i j
    have e : (U*V) i j = 1 ↔ 0 < (U*V) i j := by
      have := b i j
      omega
    rw [e, Matrix.mul_apply, WSA.sum_pos]
    exact exists_congr fun k => ⟨fun hk => ⟨Nat.pos_of_mul_pos_right hk, Nat.pos_of_mul_pos_left hk⟩,
      fun hk => Nat.mul_pos hk.1 hk.2⟩
  · intro i j k l ik kj il lj
    have x : 0 < U i k * V k j := Nat.mul_pos ik kj
    have y : 0 < U i l * V l j := Nat.mul_pos il lj
    apply Classical.byContradiction
    intro distinct
    have h := Finset.add_le_sum (f := fun t => U i t * V t j)
      (fun _ _ => Nat.zero_le _) (mem_univ k) (mem_univ l) distinct
    have z := b i j
    rw [Matrix.mul_apply] at z
    have d : 1 < U i k * V k j + U i l * V l j := by omega
    exact (not_lt_of_ge (h.trans z)) d

theorem Boxes.product {L R : I → Set Q} (h : Boxes A L R) (b : Bits A) :
    BinaryFac A (Fintype.card I) := by
  let X : Matrix Q I ℕ := Matrix.of fun i k => if i ∈ L k then 1 else 0
  let Y : Matrix I Q ℕ := Matrix.of fun k j => if j ∈ R k then 1 else 0
  refine ⟨I, _, rfl, X, Y, ?_, ?_, ?_⟩
  · intro i k
    simp only [X, Matrix.of_apply]
    split <;> decide
  · intro k j
    simp only [Y, Matrix.of_apply]
    split <;> decide
  ext i j
  rw [Matrix.mul_apply]
  by_cases a : A i j = 1
  · obtain ⟨k, ik, kj⟩ := (h.cover i j).mp a
    rw [a, Finset.sum_eq_single k]
    · simp [X, Y, ik, kj]
    · intro l _ ne
      by_cases il : i ∈ L l
      · have lj : j ∉ R l := fun lj => ne (h.disjoint i j l k il lj ik kj)
        simp [Y, lj]
      · simp [X, il]
    · simp
  · have z : A i j = 0 := by have := b i j; omega
    rw [z]
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases ik : i ∈ L k
    · have kj : j ∉ R k := fun kj => a ((h.cover i j).mpr ⟨k, ik, kj⟩)
      simp [Y, kj]
    · simp [X, ik]

theorem minimum [Fintype Q] (b : Bits A) :
    IsLeast {n | Count A n} (width A) ∧ IsLeast {n | BinaryFac A n} (width A) := by
  obtain ⟨J, fj, e, X, Y, a⟩ := factor A
  have bx : Boxes A (fun k => {i | 0 < X i k}) (fun k => {j | 0 < Y k j}) := by
    rw [a]
    exact rectangles (used (by rw [← a, e])) (a ▸ b)
  have low : ∀ {n}, BinaryFac A n → width A ≤ n := by
    rintro n ⟨K, fk, rfl, P, S, _, _, rfl⟩
    exact width_mul _ _
  refine ⟨⟨⟨J, fj, e, _, _, bx⟩, ?_⟩, ⟨e ▸ bx.product b, fun _ h => low h⟩⟩
  rintro n ⟨K, fk, rfl, L, R, h⟩
  exact low (h.product b)

theorem zero (Q : Type) : width (0 : Mat Q) = 0 := by
  let X : Matrix Q (Fin 0) ℕ := 0
  let Y : Matrix (Fin 0) Q ℕ := 0
  have h := width_mul X Y
  simpa [X, Y] using h

end Partition

end
end WSA
