import WSA.Variation.Identity
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.Perm.Basic

/-! The positive permutation identity length, using reversible letter actions. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {Q : Type} {q k : ℕ} {u v : Word}

def PermAction (Q : Type) (u v : Word) : Prop :=
  ∀ (T : Table Q), (∀ b, Function.Injective (T b)) → ∀ x, run T u x = run T v x

theorem PermAction.down [Fintype Q] (h : PermAction (Fin q) u v)
    (l : Fintype.card Q ≤ q) : PermAction Q u v := by
  intro T inj x
  let R := Fin (q - Fintype.card Q)
  let e : (Q ⊕ R) ≃ Fin q := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,R,Fintype.card_fin]; omega)
  let g (b : Bool) : Perm Q := Equiv.ofBijective (T b)
    (Finite.injective_iff_bijective.mp (inj b))
  let a (b : Bool) : Perm (Fin q) := e.symm.trans
    ((Equiv.sumCongr (g b) (Equiv.refl R)).trans e)
  let f (z : Q) := e (.inl z)
  have i : Function.Injective f := e.injective.comp Sum.inl_injective
  let S : Table (Fin q) := fun b => a b
  have step (b y) : f (T b y) = S b (f y) := by
    change e (.inl (T b y)) = e (Equiv.sumCongr (g b) (Equiv.refl R)
      (e.symm (e (.inl y))))
    rw [e.symm_apply_apply]
    rfl
  apply i
  rw [run_hom T S f step,run_hom T S f step,h S (fun b => (a b).injective)]

theorem PermAction.iff_perms [Fintype Q] :
    PermAction Q u v ↔ ∀ (T : Bool → Perm Q) x,
      run (fun b => T b) u x = run (fun b => T b) v x := by
  refine ⟨fun h T => h _ (fun b => (T b).injective),?_⟩
  intro h T i
  exact h (fun b => Equiv.ofBijective (T b) (Finite.injective_iff_bijective.mp (i b)))

def PermLength (q k : ℕ) :=
  ∃ x y : Word, x.length = k ∧ y.length = k ∧ x ≠ y ∧ PermAction (Fin q) x y

def hS (q : ℕ) := sInf {k | PermLength q k}

theorem CommonLength.perm (h : CommonLength q k) : PermLength q k := by
  obtain ⟨u,v,a,b,d,e⟩ := h
  exact ⟨u,v,a,b,d,fun T _ => e T⟩

theorem hS_spec (q : ℕ) : PermLength q (hS q) :=
  Nat.sInf_mem (show {k | PermLength q k}.Nonempty from ⟨_,(hT_spec q).perm⟩)

theorem hS_le (h : PermLength q k) : hS q ≤ k := Nat.sInf_le h

theorem hS_le_hT (q : ℕ) : hS q ≤ hT q := hS_le (hT_spec q).perm

theorem hS_pos (q : ℕ) : 0 < hS q := by
  obtain ⟨u,v,a,b,d,_⟩ := hS_spec q
  by_contra! h
  have e : hS q = 0 := by omega
  rw [e,List.length_eq_zero_iff] at a b
  exact d (a.trans b.symm)

theorem balanced_hS (q : ℕ) :
    ∃ x y, PairAt (2*hS q) x y ∧ PermAction (Fin q) x y := by
  obtain ⟨u,v,a,b,d,g⟩ := hS_spec q
  refine ⟨u++v,v++u,⟨⟨by simp [a,b],fun i => by simp [Nat.add_comm]⟩,
    by simp [a,b,two_mul],fun e => d (cat_left_eq (a.trans b.symm) e)⟩,?_⟩
  intro T i x
  rw [run_append,run_append,g T i x,g T i]

end
end WSA
