import WSA.Prime.Jordan

/-! Double transitivity from a prime-order element of sufficiently small support. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Jordan

variable {p m : ℕ} [Fact p.Prime] {Q : Type} [Fintype Q] [DecidableEq Q]
  {G : Subgroup (Perm Q)} {C : Set (Perm Q)} {W : Finset Q} {x y : Q} {g : Perm Q}

omit [Fact p.Prime] in
theorem Supported.used (a : Supported G W) (sub : C ⊆ G) : Jordan.used C ⊆ W := by
  intro x i
  obtain ⟨g,t,m⟩ := mem_used.mp i
  exact a _ (sub t) (Perm.mem_support.mpr m)

omit [Fact p.Prime] [DecidableEq Q] in
theorem area_piece (norm : ∀ a ∈ G, ∀ b ∈ C, a*b*a⁻¹ ∈ C) (x : Q) :
    Piece G (area C x) := by
  intro g i y r s z t
  have v := ((mem_area.mp r).symm.trans (mem_area.mp t)).conj (norm g i)
  exact mem_area.mpr ((mem_area.mp s).trans v)

theorem Primitive.connected (h : Primitive G W) (b : Family p m C)
    (sub : C ⊆ G) (norm : ∀ a ∈ G, ∀ f ∈ C, a*f*a⁻¹ ∈ C) : Connected C := by
  intro x u y v
  have r := b.odd.trans_le (b.large (Set.Subset.refl _) u)
  have f := h.pieces (area C x) ((area_used u).trans (h.onSet.used sub))
    (area_piece norm x) (by omega)
  apply mem_area.mp
  rw [f]
  exact h.onSet.used sub v

def primeSet (p m : ℕ) (G : Subgroup (Perm Q)) : Set (Perm Q) :=
  {g | g ∈ G ∧ g^p = 1 ∧ g.support.card ≤ m*p}

omit [Fact p.Prime] in
theorem primeSet_norm (a : Perm Q) (i : a ∈ G)
    (g : Perm Q) (t : g ∈ primeSet p m G) : a*g*a⁻¹ ∈ primeSet p m G := by
  refine ⟨G.mul_mem (G.mul_mem i t.1) (G.inv_mem i),?_,?_⟩
  · simp [conj_pow,t.2.1]
  · rw [Perm.card_support_conj]; exact t.2.2

theorem Primitive.first (h : Primitive G W) (i : g ∈ G) (ord : g^p = 1)
    (mv : g ≠ 1) (odd : 2 < p) (few : m < p) (size : g.support.card ≤ m*p)
    (room : m*p + m*m < W.card) : Double G W := by
  let C := primeSet p m G
  have sub : C ⊆ G := fun _ a => a.1
  have family : Family p m C := ⟨odd,few,fun _ e => e.2.1,fun _ e => e.2.2,
    fun a i => primeSet_norm a (sub i)⟩
  have tr := h.connected family sub primeSet_norm
  obtain ⟨H,d,k,r,b⟩ := family.one_orbit tr (show g ∈ C from ⟨i,ord,size⟩)
  have w := h.onSet.used (d.trans sub)
  have n : (used H).Nonempty := by
    by_contra v
    apply mv
    ext x
    exact Classical.byContradiction fun e => v ⟨_,mem_used.mpr ⟨_,k,e⟩⟩
  obtain ⟨x,u⟩ := n
  exact h.double (Local.of_connected (d.trans sub) r)
    ⟨w,fun v => not_lt.mpr (card_le_card v) (b.trans_lt room)⟩
    ((lt_trans (by decide : 1 < 2) odd).trans_le
      ((family.large d u).trans (card_le_card (area_used u))))

end Jordan

end
end WSA
