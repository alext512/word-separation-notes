import WSA.Permutations
import Mathlib.Data.Nat.Lattice

/-!
Ordinary natural matrix factorizations. A shortest factorization of a
zero-one matrix uses both sides of each coordinate, so both factors are
zero-one. Working first over all natural entries makes monotonicity automatic.
-/
namespace WSA
open ReversalCore
open scoped Classical
noncomputable section

variable {Q I : Type} {A B : Mat Q}

def Fac (A : Mat Q) (m : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I = m ∧
    ∃ (U : Matrix Q I ℕ) (V : Matrix I Q ℕ), A = U * V

def width (A : Mat Q) := sInf {m | Fac A m}

theorem width_mul [Fintype I] (U : Matrix Q I ℕ) (V : Matrix I Q ℕ) :
    width (U*V) ≤ Fintype.card I :=
  Nat.sInf_le (s := {m | Fac (U*V) m}) ⟨I,_,rfl,U,V,rfl⟩

theorem fac_self [Fintype Q] (A : Mat Q) : Fac A (Fintype.card Q) :=
  ⟨Q,_,rfl,1,A,(one_mul A).symm⟩

theorem width_le [Fintype Q] (A : Mat Q) : width A ≤ Fintype.card Q :=
  Nat.sInf_le (s := {m | Fac A m}) (fac_self A)

theorem factor [Fintype Q] (A : Mat Q) : Fac A (width A) :=
  Nat.sInf_mem (show {m | Fac A m}.Nonempty from ⟨_,fac_self A⟩)

theorem width_pos [Fintype Q] (h : A ≠ 0) : 0 < width A := by
  obtain ⟨I,f,hc,U,V,e⟩ := factor A
  by_contra! hz
  haveI : IsEmpty I := Fintype.card_eq_zero_iff.mp (by omega)
  apply h
  rw [e]
  ext i j
  simp [Matrix.mul_apply]

theorem width_l [Fintype Q] (A B : Mat Q) : width (A*B) ≤ width A := by
  obtain ⟨I,f,h,U,V,e⟩ := factor A
  rw [← h,e,Matrix.mul_assoc]
  exact width_mul _ _

theorem width_r [Fintype Q] (A B : Mat Q) : width (A*B) ≤ width B := by
  obtain ⟨I,f,h,U,V,e⟩ := factor B
  rw [← h,e,← Matrix.mul_assoc]
  exact width_mul _ _

theorem width_subword [Fintype Q] (T : Tab Q) {u v : Word}
    (h : ∃ a b, v = a ++ u ++ b) : width (val T v) ≤ width (val T u) := by
  obtain ⟨a,b,rfl⟩ := h
  rw [val_append,val_append]
  exact (width_l _ _).trans (width_r _ _)

variable [Fintype I] {U : Matrix Q I ℕ} {V : Matrix I Q ℕ}

theorem omit_coordinate (k : I) (h : ∀ i j, U i k * V k j = 0) :
    width (U*V) < Fintype.card I := by
  let L : Matrix Q {x : I // x ≠ k} ℕ := Matrix.of fun i t => U i t.val
  let R : Matrix {x : I // x ≠ k} Q ℕ := Matrix.of fun t j => V t.val j
  have eq : L*R = U*V := by
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · intro t ht
      have et : t = k := by_contra fun ne => ht ⟨⟨t,ne⟩,rfl⟩
      subst t
      exact h _ _
    · intro t
      rfl
  rw [← eq]
  exact lt_of_le_of_lt (width_mul L R) (Fintype.card_subtype_lt (x := k) (fun f => f rfl))

structure Used (U : Matrix Q I ℕ) (V : Matrix I Q ℕ) : Prop where
  left : ∀ k, ∃ i, 0 < U i k
  right : ∀ k, ∃ j, 0 < V k j

theorem used (h : Fintype.card I ≤ width (U*V)) : Used U V := by
  constructor
  · intro k
    by_contra! dead
    exact (not_lt_of_ge h) (omit_coordinate k (by
      intro i j
      rw [Nat.eq_zero_of_le_zero (dead i),zero_mul]))
  · intro k
    by_contra! dead
    exact (not_lt_of_ge h) (omit_coordinate k (by
      intro i j
      rw [Nat.eq_zero_of_le_zero (dead j),mul_zero]))

theorem bounded_term (i : Q) (k : I) (j : Q) :
    U i k * V k j ≤ (U*V) i j := by
  rw [Matrix.mul_apply]
  exact Finset.single_le_sum (f := fun t => U i t * V t j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

theorem Used.bits (a : Used U V) (b : Bits (U*V)) : Bits U ∧ Bits V := by
  constructor
  · intro i k
    obtain ⟨j,h⟩ := a.right k
    exact (Nat.le_mul_of_pos_right _ h).trans ((bounded_term i k j).trans (b i j))
  · intro k j
    obtain ⟨i,h⟩ := a.left k
    exact (Nat.le_mul_of_pos_left _ h).trans ((bounded_term i k j).trans (b i j))

theorem Used.inner (a : Used U V) {M : Mat I} (b : Bits (U*M*V)) : Bits M := by
  intro i j
  obtain ⟨x,hx⟩ := a.left i
  obtain ⟨y,hy⟩ := a.right j
  have e : U x i * M i j ≤ (U*M) x j := by
    rw [Matrix.mul_apply]
    exact Finset.single_le_sum (f := fun t => U x t * M t j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact (Nat.le_mul_of_pos_left _ hx).trans (e.trans
    ((Nat.le_mul_of_pos_right _ hy).trans ((bounded_term x j y).trans (b x y))))

theorem full_inner {M : Mat I} (h : Fintype.card I ≤ width (U*M*V)) : Full M := by
  have l := (used h).left
  rw [Matrix.mul_assoc] at h
  have r := (used h).right
  constructor
  · intro i
    obtain ⟨j,hj⟩ := r i
    rw [Matrix.mul_apply,sum_pos] at hj
    obtain ⟨k,hk⟩ := hj
    exact sum_pos.mpr ⟨k,Nat.pos_of_mul_pos_right hk⟩
  · intro j
    obtain ⟨i,hi⟩ := l j
    rw [Matrix.mul_apply,sum_pos] at hi
    obtain ⟨k,hk⟩ := hi
    exact sum_pos.mpr ⟨k,Nat.pos_of_mul_pos_left hk⟩

theorem perm_inner {M : Mat I} (a : Used U V)
    (h : Fintype.card I ≤ width (U*M*V)) (b : ∀ k : ℕ, Bits (U*M^k*V)) : PermMat M :=
  (full_inner h).perm fun k => a.inner (b k)

end
end WSA
