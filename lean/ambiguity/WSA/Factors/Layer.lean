import WSA.Factors.Triangular
import WSA.Variation.Exceptional

/-! The action on successive quotients of an arbitrary invariant flag. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Factors

open Matrix LinearMap Polynomial

variable {Q : Type} [Fintype Q] {f : Perm Q} {F : ℕ → Space Q}
  (inv : ∀ j, Invar (shiftOp f) (F j))

def cut (F : ℕ → Space Q) (j : ℕ) := (F j).comap (F (j+1)).subtype

def inside (j : ℕ) : Module.End ℚ (F j) := (shiftOp f).restrict (inv j)

omit [Fintype Q] in
theorem nested (j : ℕ) (x : F (j+1)) (h : x ∈ cut F j) :
    inside inv (j+1) x ∈ cut F j := inv j _ h

def layer (j : ℕ) : Module.End ℚ (F (j+1) ⧸ cut F j) :=
  (cut F j).mapQ (cut F j) (inside inv (j+1)) (fun {x} => nested inv j x)

def outside (j : ℕ) : Module.End ℚ (Col Q ⧸ F j) :=
  (F j).mapQ (F j) (shiftOp f) (fun {x} => inv j x)

def nest (m : Monotone F) (j : ℕ) : (cut F j) ≃ₗ[ℚ] F j where
  toFun x := ⟨x.val,x.property⟩
  invFun x := ⟨⟨x.val,m (Nat.le_succ j) x.property⟩,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem next (m : Monotone F) (j : ℕ) :
    chi (inside inv (j+1)) = chi (inside inv j) * chi (layer inv j) := by
  rw [divide (inside inv (j+1)) (cut F j) (nested inv j)]
  exact congrArg (· * chi (layer inv j))
    (intertwine _ (inside inv j) (nest m j) (fun x => rfl))

theorem final (j : ℕ) :
    chi (shiftOp f) = chi (inside inv j) * chi (outside inv j) :=
  divide _ _ (inv j)

omit [Fintype Q] in
theorem exceptional (j : ℕ) : Exceptional f F j ↔ layer inv j ≠ 1 := by
  constructor
  · rintro ⟨x,hx,r⟩ e
    let y : F (j+1) := ⟨x,hx⟩
    have k := LinearMap.congr_fun e ((cut F j).mkQ y)
    exact r ((Submodule.Quotient.eq (cut F j) (x := inside inv (j+1) y) (y := y)).mp k)
  · intro ne
    by_contra he
    apply ne
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (cut F j).mkQ_surjective x
    apply (Submodule.Quotient.eq (cut F j) (x := inside inv (j+1) y) (y := y)).mpr
    exact Classical.byContradiction fun g => he ⟨y,y.property,g⟩

omit [Fintype Q] in
theorem iterate_inside (j n : ℕ) (x : F j) :
    ((inside inv j ^ n) x).val = (shiftOp f ^ n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ' (shiftOp f),Module.End.mul_apply,Module.End.mul_apply]
    exact congrArg (shiftOp f) ih

omit [Fintype Q] in
theorem iterate_layer (j n : ℕ) (x : F (j+1)) :
    (layer inv j ^ n) ((cut F j).mkQ x) = (cut F j).mkQ ((inside inv (j+1) ^ n) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ' (inside inv (j+1)),Module.End.mul_apply,Module.End.mul_apply,ih]
    rfl

omit [Fintype Q] in
theorem period (j : ℕ) : layer inv j ^ orderOf f = 1 := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (cut F j).mkQ_surjective x
  rw [iterate_layer,Module.End.one_apply]
  apply congrArg
  apply Subtype.ext
  rw [iterate_inside]
  funext i
  rw [shift_power_apply,← Perm.coe_pow,pow_orderOf_eq_one]
  rfl

end Factors

end
end WSA
