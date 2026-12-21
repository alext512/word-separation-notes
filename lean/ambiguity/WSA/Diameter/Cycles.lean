import WSA.Diameter.Weight
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.GroupTheory.Perm.Support
import Mathlib.GroupTheory.OrderOfElement

/-! Forcing divisibility by prescribing disjoint cycles of successive lengths. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Diameter

abbrev Pins (L : ℕ) := Σ i : Fin L, ZMod (i.val+1)

def advance (L : ℕ) : Perm (Pins L) :=
  Equiv.sigmaCongrRight (fun i : Fin L => Equiv.addRight (1 : ZMod (i.val+1)))

theorem pins_card (L : ℕ) : Fintype.card (Pins L) ≤ L^2 := by
  rw [Fintype.card_sigma]
  have h (i : Fin L) (_ : i ∈ (univ : Finset (Fin L))) :
      Fintype.card (ZMod (i.val+1)) ≤ L := by
    rw [ZMod.card]
    exact i.isLt
  apply (sum_le_sum h).trans_eq
  rw [sum_const_nat (m := L) (fun _ _ => rfl),card_univ,Fintype.card_fin,sq]

variable {Q : Type} {g : Perm Q} {L : ℕ}

theorem pins_order (x : Pins L ↪ Q) (ok : ∀ i, g (x i) = x (advance L i))
    (d : ℕ) (v : 0 < d) (u : d ≤ L) : d ∣ orderOf g := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero v.ne'
  let i : Fin L := ⟨j,u⟩
  let y (a : ZMod (j+1)) := x ⟨i,a⟩
  have inj : Function.Injective y := fun _ _ e => eq_of_heq (Sigma.mk.inj (x.injective e)).2
  have cond (a : ZMod (j+1)) : g (y a) = y (a+1) := ok ⟨i,a⟩
  have eq (n : ℕ) : (g^n) (y 0) = y n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',Perm.mul_apply,ih,cond,Nat.cast_succ]
  have e := eq (orderOf g)
  rw [pow_orderOf_eq_one,Perm.one_apply] at e
  exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp (inj e.symm)

end Diameter

end
end WSA
