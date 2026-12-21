import WSA.Variation.Sampling
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Rational path operators and the mean of one rotation step. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

abbrev Col (Q : Type) := Q → ℚ
abbrev Op (Q : Type) := Module.End ℚ (Col Q)

variable {Q : Type} {T : Tab Q} {f : Equiv.Perm Q} {x y : Col Q} {i j : Q} {q t a b : ℕ}

def Spins (T : Tab Q) (f : Equiv.Perm Q) := ∀ i j, T false i j ↔ f i = j

def orbit (f : Equiv.Perm Q) (i : Q) : Set Q := {j | ∃ n : ℕ, f^[n] i = j}

/-- A set of representatives covering the moved points. The cycle lengths need not be distinct. -/
def Covers (f : Equiv.Perm Q) (S : Finset Q) :=
  ∀ i, f i ≠ i → ∃ j ∈ S, i ∈ orbit f j

def PrimeCycles (f : Equiv.Perm Q) (t : ℕ) :=
  (∀ i, f i ≠ i → (Function.minimalPeriod f i).Prime) ∧
  ∃ S : Finset Q, S.card ≤ t ∧ Covers f S

def RotorClass (T : Tab Q) (t : ℕ) := ∃ f, Spins T f ∧ PrimeCycles f t

def shiftOp (f : Equiv.Perm Q) : Op Q where
  toFun x i := x (f i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Fixed (f : Equiv.Perm Q) (x : Col Q) := ∀ i, x (f i) = x i

theorem Fixed.iter (h : Fixed f x) (n : ℕ) (i : Q) : x (f^[n] i) = x i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',h,ih]

theorem Fixed.pow (h : Fixed f x) (n : ℕ) : (shiftOp f ^ n) x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',Module.End.mul_apply,ih]; exact funext h

theorem shift_power_apply (f : Equiv.Perm Q) (n : ℕ) (x : Col Q) (i : Q) :
    (shiftOp f ^ n) x i = x (f^[n] i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [pow_succ',Module.End.mul_apply,Function.iterate_succ_apply]; exact ih _

def turn (a : ℕ) : Word := List.replicate a false ++ [true]

variable [Fintype Q]

theorem period_pos (f : Equiv.Perm Q) (i : Q) : 0 < Function.minimalPeriod f i :=
  Function.minimalPeriod_pos_of_mem_periodicPts (f.injective.mem_periodicPts i)

def act (T : Tab Q) (w : Word) : Op Q where
  toFun x i := ∑ j, (val T w i j : ℚ) * x j
  map_add' x y := by
    ext i
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,mul_left_comm]

theorem act_apply (T : Tab Q) (w : Word) (x : Col Q) (i : Q) :
    act T w x i = ∑ j, (val T w i j : ℚ) * x j := rfl

@[simp] theorem act_nil (T : Tab Q) : act T [] = 1 := by
  apply LinearMap.ext
  intro x
  funext i
  simp [act_apply,Matrix.one_apply]

theorem act_cat (T : Tab Q) (u v : Word) : act T (u++v) = act T u * act T v := by
  apply LinearMap.ext
  intro x
  funext i
  simp only [act_apply,Module.End.mul_apply,val_append,Matrix.mul_apply,Nat.cast_sum,
    Nat.cast_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem Spins.act (s : Spins T f) : WSA.act T [false] = shiftOp f := by
  apply LinearMap.ext
  intro x
  funext i
  simp [act_apply,s _,shiftOp]

theorem Spins.zeros (s : Spins T f) (n : ℕ) :
    WSA.act T (List.replicate n false) = shiftOp f ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,← List.singleton_append,act_cat,s.act,ih,pow_succ']

theorem Spins.turn (s : Spins T f) (n : ℕ) :
    WSA.act T (WSA.turn n) = shiftOp f ^ n * WSA.act T [true] := by
  rw [WSA.turn,act_cat,s.zeros]

theorem act_mono (T : Tab Q) (w : Word) (h : x ≤ y) : act T w x ≤ act T w y := by
  intro i
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (Nat.cast_nonneg _))

theorem act_nonneg (T : Tab Q) (w : Word) (h : 0 ≤ x) : 0 ≤ act T w x := by
  simpa only [map_zero] using act_mono T w h

theorem act_path {w : Word} (h : 0 ≤ x) (e : Path T w i j) : x j ≤ act T w x i := by
  have g : (1:ℚ) ≤ val T w i j := by exact_mod_cast (show 1 ≤ val T w i j from (support _ _ _ _).mpr e)
  exact (le_mul_of_one_le_left (h j) g).trans (Finset.single_le_sum
    (f := fun z => (val T w i z : ℚ)*x z)
    (fun z _ => mul_nonneg (Nat.cast_nonneg _) (h z)) (Finset.mem_univ _))

theorem act_le (e : EU T) (w : Word) (h : 0 ≤ x) (i : Q) :
    act T w x i ≤ ∑ j, x j := by
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_of_le_one_left (h j) (by exact_mod_cast e w i j)

def driftMean (T : Tab Q) (q : ℕ) (x : Col Q) : Col Q := fun i =>
  (Rotation.sample q).avg (fun a => act T (turn a) x i)

theorem Spins.mean (s : Spins T f) (size : Fintype.card Q ≤ q) (x : Col Q) (i : Q) :
    driftMean T q x i =
    (∑ a ∈ Finset.range (Function.minimalPeriod f i), WSA.act T [true] x (f^[a] i)) /
      (Function.minimalPeriod f i : ℚ) := by
  unfold driftMean
  simp only [s.turn,Module.End.mul_apply,shift_power_apply]
  apply Rotation.sample_avg (period_pos _ _) (Function.minimalPeriod_le_card.trans size)
  intro n
  rw [Function.iterate_add_minimalPeriod_eq]

theorem act_drift (T : Tab Q) (q : ℕ) (u : Word) (x : Col Q) (i : Q) :
    (Rotation.sample q).avg (fun a => act T (u++turn a) x i) =
      act T u (driftMean T q x) i := by
  simp only [act_cat,Module.End.mul_apply,act_apply,Draw.avg_sum,Draw.avg_smul,driftMean]

end
end WSA
