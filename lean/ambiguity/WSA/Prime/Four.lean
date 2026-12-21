import WSA.Prime.Next

/-! Derive four-point transitivity with the room needed for two successive stabilizers. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Jordan

variable {p m : ℕ} [Fact p.Prime] {Q : Type} [Fintype Q] [DecidableEq Q]
  {G : Subgroup (Perm Q)} {W : Finset Q} {x : Q} {g : Perm Q}

def Multi (G : Subgroup (Perm Q)) (W : Finset Q) : ℕ → Prop
  | 0 => True
  | k+1 => Trans G W ∧ ∀ x ∈ W, Multi (stop G x) (W.erase x) k

omit [Fintype Q] [Fact p.Prime] in
theorem Multi.tr {k : ℕ} (h : Multi G W (k+1)) : Trans G W := h.1

omit [Fintype Q] [Fact p.Prime] in
theorem Multi.two {k : ℕ} (h : Multi G W (k+2)) : Double G W :=
  fun x a => (h.2 x a).tr

omit [Fintype Q] [Fact p.Prime] in
theorem Multi.lower {k : ℕ} (h : Multi G W (k+1)) : Multi G W k := by
  induction k generalizing G W with
  | zero => trivial
  | succ k ih => exact ⟨h.tr,fun y a => ih (h.2 y a)⟩

omit [Fact p.Prime] in
theorem Trans.fix_point (tr : Trans G W) (hw : Supported G W) (a : x ∈ W)
    (i : g ∈ G) (ord : g^p = 1) (v : g ≠ 1) (size : g.support.card < W.card) :
    ∃ h ∈ stop G x, h^p = 1 ∧ h ≠ 1 ∧ h.support.card = g.support.card := by
  have b := rest_card (hw _ i)
  obtain ⟨y,c⟩ := card_pos.mp (show 0 < (resting W g).card by omega)
  obtain ⟨w,r⟩ := mem_resting.mp c
  obtain ⟨k,j,e⟩ := tr y w x a
  refine ⟨k*g*k⁻¹,⟨G.mul_mem (G.mul_mem j i) (G.inv_mem j),?_⟩,?_,?_,Perm.card_support_conj⟩
  · rw [← e]
    simp [r]
  · simp [conj_pow,ord]
  · intro l
    have d := Perm.one_lt_card_support_of_ne_one v
    have C : (k*g*k⁻¹).support.card = g.support.card := Perm.card_support_conj
    rw [l] at C
    simp at C
    omega

theorem Primitive.four (h : Primitive G W) (i : g ∈ G) (ord : g^p = 1) (v : g ≠ 1)
    (odd : 2 < p) (few : m < p) (size : g.support.card ≤ m*p)
    (half : 2*g.support.card < W.card) (room : m*p + m*m + 2 < W.card) :
    Multi G W 4 := by
  have two := h.first i ord v odd few size (by omega)
  refine ⟨h.trans,fun x a => ?_⟩
  have f := two.next h.trans h.onSet i ord v few size (by omega) a
  obtain ⟨k,j,q,u,e⟩ := h.trans.fix_point h.onSet a i ord v (by omega)
  have w := card_erase_of_mem a
  have r := f.first j q u odd few (by omega) (by omega)
  refine ⟨f.trans,fun y b => ?_⟩
  have z := r.next f.trans f.onSet j q u few (by omega) (by omega) b
  obtain ⟨l,s,t,mv,d⟩ := f.trans.fix_point f.onSet b j q u (by omega)
  have l' := card_erase_of_mem b
  have R := z.first s t mv odd few (by omega) (by omega)
  exact ⟨z.trans,fun w c => ⟨R w c,fun _ _ => trivial⟩⟩

end Jordan

end
end WSA
