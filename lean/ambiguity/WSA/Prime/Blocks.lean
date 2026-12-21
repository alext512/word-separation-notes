import WSA.Prime.Design

/-! Block sizes and the action of prime-order elements on transported blocks. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Jordan

variable {Q : Type} [Fintype Q] [DecidableEq Q] {G : Subgroup (Perm Q)}
  {W B : Finset Q} {x y : Q} {g : Perm Q}

theorem Piece.twice (h : Piece G B) (tr : Trans G W) (hw : Supported G W)
    (sub : B ⊆ W) (non : B.Nonempty) (ne : B ≠ W) : 2 * B.card ≤ W.card := by
  obtain ⟨x,u⟩ := non
  have v : ¬ W ⊆ B := fun a => ne (Subset.antisymm sub a)
  obtain ⟨z,t,o⟩ := not_subset.mp v
  obtain ⟨g,i,d⟩ := tr x (sub u) z t
  have s : B.image g ⊆ W := by
    intro w r
    obtain ⟨y,e,rfl⟩ := mem_image.mp r
    exact hw.mem i (sub e)
  have f : Disjoint (B.image g) B := by
    refine disjoint_left.mpr fun w r e => ?_
    obtain ⟨y,k,rfl⟩ := mem_image.mp r
    exact o (d ▸ h g i y k e x u)
  have t := card_le_card (union_subset s sub)
  rwa [card_union_of_disjoint f,card_image_of_injective B g.injective,← two_mul] at t

omit [Fintype Q] in
theorem Piece.image (h : Piece (stop G x) B) (i : g ∈ G) :
    Piece (stop G (g x)) (B.image g) := by
  rintro a ⟨k,f⟩ y hy u z hz
  obtain ⟨y,yy,rfl⟩ := mem_image.mp hy
  obtain ⟨z,zz,rfl⟩ := mem_image.mp hz
  obtain ⟨w,hw,r⟩ := mem_image.mp u
  have a1 : g⁻¹*a*g ∈ stop G x :=
    ⟨G.mul_mem (G.mul_mem (G.inv_mem i) k) i,by simp [f]⟩
  have a2 : (g⁻¹*a*g) y ∈ B := by simpa [← r] using hw
  exact mem_image.mpr ⟨_,h _ a1 y yy a2 z zz,by simp⟩

omit [Fintype Q] [DecidableEq Q] in
theorem stable_pow (r : ∀ x ∈ B, g x ∈ B) (a : x ∈ B) (n : ℕ) : (g^n) x ∈ B := by
  induction n with
  | zero => exact a
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply]
    exact r _ ih

variable {p m : ℕ} [Fact p.Prime]

omit [Fintype Q] [DecidableEq Q] in
theorem Piece.small (h : Piece G B) (i : g ∈ G) (ord : g^p = 1) (d : B.card < p)
    (a : x ∈ B) (u : g x = x) (t : y ∈ B) : g y = y := by
  by_contra v
  let f (k : ZMod p) : B := ⟨rot g k y,stable_pow (h g i x a (u.symm ▸ a)) t _⟩
  have q := Fintype.card_le_of_injective f (fun _ _ l => rot_inj ord v (congrArg Subtype.val l))
  rw [ZMod.card,Fintype.card_coe] at q
  exact not_le.mpr d q

theorem Piece.large (h : Piece G B) (i : g ∈ G) (ord : g^p = 1)
    (size : g.support.card ≤ m*p) (d : m < B.card) : ∀ x ∈ B, g x ∈ B := by
  have q : ¬ ∀ k : ZMod p, k ≠ 0 → ∀ x ∈ B, rot g k x ∉ B :=
    fun z => not_le.mpr d (spaced ord size z)
  push_neg at q
  obtain ⟨k,t,x,a,b⟩ := q
  obtain ⟨n,r⟩ := rot_sweep ord t 1
  rw [rot_one] at r
  exact fun y v => r ▸ stable_pow (h _ (rot_mem i k) x a b) v n

def resting (W : Finset Q) (g : Perm Q) : Finset Q := W \ g.support

omit [Fact p.Prime] in
@[simp] theorem mem_resting : x ∈ resting W g ↔ x ∈ W ∧ g x = x := by
  simp [resting,Perm.mem_support]

omit [Fact p.Prime] in
theorem rest_sub (W : Finset Q) (g : Perm Q) : resting W g ⊆ W := sdiff_subset

omit [Fact p.Prime] in
theorem rest_dis (W : Finset Q) (g : Perm Q) : Disjoint (resting W g) g.support :=
  disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2

omit [Fact p.Prime] in
theorem rest_card (s : g.support ⊆ W) : (resting W g).card + g.support.card = W.card :=
  card_sdiff_add_card_eq_card s

end Jordan

end
end WSA
