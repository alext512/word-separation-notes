import WSA.Prime.Sumset
import Mathlib.GroupTheory.Perm.Support

/-! Cyclic shifts on prime-order supports. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Jordan

variable {p : ℕ} [Fact p.Prime] {Q : Type} {g : Perm Q} {x y z : Q} {j k : ZMod p}

def rot (g : Perm Q) (j : ZMod p) : Perm Q := g^j.val

def Along (p : ℕ) (g : Perm Q) (x y : Q) : Prop := ∃ i : ZMod p, rot g i x = y

omit [Fact p.Prime] in
@[simp] theorem rot_zero (g : Perm Q) : rot g (0 : ZMod p) = 1 := by simp [rot]

@[simp] theorem rot_one (g : Perm Q) : rot g (1 : ZMod p) = g := by
  letI : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  simp [rot,ZMod.val_one]

omit [Fact p.Prime] in
theorem rot_fixed (a : g x = x) (j : ZMod p) : rot g j x = x := by
  unfold rot
  generalize j.val = n
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',Perm.mul_apply,ih,a]

theorem rot_add (order : g^p = 1) (j k : ZMod p) :
    rot g (j+k) = rot g j * rot g k := by
  unfold rot
  rw [ZMod.val_add,← pow_add]
  conv_rhs =>
    rw [← Nat.mod_add_div (j.val + k.val) p,pow_add,pow_mul,order,one_pow,mul_one]

theorem rot_sub (order : g^p = 1) (j k : ZMod p) (x : Q) :
    rot g (j-k) (rot g k x) = rot g j x := by
  rw [← Perm.mul_apply,← rot_add order,sub_add_cancel]

theorem rot_inv (order : g^p = 1) (j : ZMod p) :
    rot g (-j) = (rot g j)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← rot_add order,neg_add_cancel,rot_zero]

theorem rot_sweep (order : g^p = 1) (e : k ≠ 0) (j : ZMod p) :
    ∃ n : ℕ, (rot g k)^n = rot g j := by
  obtain ⟨n,h⟩ := steps k e 0 j
  rw [zero_add] at h
  subst j
  refine ⟨n,?_⟩
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,rot_add order]

theorem rot_inj (order : g^p = 1) (m : g x ≠ x) :
    Function.Injective (fun j : ZMod p => rot g j x) := by
  intro i l h
  change rot g i x = rot g l x at h
  by_contra ne
  have t : rot g (i-l) x = x := by
    apply (rot g l).injective
    rw [← Perm.mul_apply,← rot_add order,add_sub_cancel,h]
  obtain ⟨n,r⟩ := rot_sweep order (sub_ne_zero.mpr ne) 1
  rw [rot_one] at r
  apply m
  rw [← r]
  clear r
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply,ih,t]

theorem Along.refl (p : ℕ) [Fact p.Prime] (g : Perm Q) (x : Q) : Along p g x x :=
  ⟨0,by simp⟩

theorem Along.next (p : ℕ) [Fact p.Prime] (g : Perm Q) (x : Q) : Along p g x (g x) :=
  ⟨1,by simp⟩

theorem Along.symm (h : Along p g x y) (order : g^p = 1) : Along p g y x := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨-i,by rw [rot_inv order]; simp⟩

theorem Along.trans (h : Along p g x y) (u : Along p g y z) (order : g^p = 1) :
    Along p g x z := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨l,rfl⟩ := u
  exact ⟨l+i,by rw [rot_add order]; rfl⟩

omit [Fact p.Prime] in
theorem Along.moves (h : Along p g x y) (ne : x ≠ y) : g x ≠ x := by
  obtain ⟨i,rfl⟩ := h
  exact fun a => ne (rot_fixed a i).symm

omit [Fact p.Prime] in
theorem Along.conj (h : Along p g x y) (a : Perm Q) :
    Along p (a*g*a⁻¹) (a x) (a y) := by
  obtain ⟨i,rfl⟩ := h
  refine ⟨i,?_⟩
  simp [rot,conj_pow]

omit [Fact p.Prime] in
theorem rot_mem {H : Subgroup (Perm Q)} (h : g ∈ H) (i : ZMod p) : rot g i ∈ H :=
  H.pow_mem h _

variable [Fintype Q] [DecidableEq Q] {S : Finset Q} {m : ℕ}

omit [Fact p.Prime] in
theorem rot_support (g : Perm Q) (k : ZMod p) (x : Q) :
    rot g k x ∈ g.support ↔ x ∈ g.support := by
  simp only [Perm.mem_support,rot]
  rw [← Perm.mul_apply,(Commute.refl g).pow_right k.val |>.eq,Perm.mul_apply]
  exact ((g^k.val).injective.ne_iff)

theorem spaced (order : g^p = 1) (bound : g.support.card ≤ m*p)
    (h : ∀ i : ZMod p, i ≠ 0 → ∀ x ∈ S, rot g i x ∉ S) : S.card ≤ m := by
  have mov (x : S) : g x.val ≠ x.val :=
    fun d => h 1 one_ne_zero x.val x.property ((rot_fixed d (1 : ZMod p)).symm ▸ x.property)
  let f (z : S × ZMod p) : g.support :=
    ⟨rot g z.2 z.1.val,(rot_support g _ _).mpr (Perm.mem_support.mpr (mov z.1))⟩
  have inj : Function.Injective f := by
    rintro ⟨x,i⟩ ⟨y,j⟩ v
    have e : rot g i x.val = rot g j y.val := congrArg Subtype.val v
    have a : rot g (i-j) x.val = y.val := by
      apply (rot g j).injective
      rw [← Perm.mul_apply,← rot_add order,add_sub_cancel,e]
    have b : i = j := Classical.byContradiction fun n =>
      h (i-j) (sub_ne_zero.mpr n) _ x.property (a.symm ▸ y.property)
    subst j
    rw [Subtype.ext ((rot g i).injective e)]
  have l := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,ZMod.card] at l
  exact Nat.le_of_mul_le_mul_right (l.trans bound) (Fact.out : p.Prime).pos

end Jordan

end
end WSA
