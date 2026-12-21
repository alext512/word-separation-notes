import WSA.Laws.Action
import Mathlib.Data.Fintype.Perm

/-! The action on the translates of a block in an imprimitive transitive group. -/
namespace WSA
open ReversalCore Equiv Finset
open scoped Classical
noncomputable section

namespace Laws

variable {Q R : Type} [Fintype Q] [DecidableEq R] {φ : Q → R} {y : R}

def fiber (φ : Q → R) (y : R) : Finset Q := univ.filter (fun x => φ x = y)

@[simp] theorem mem_fiber {x : Q} : x ∈ fiber φ y ↔ φ x = y := by simp [fiber]

theorem uniform_card [Fintype R] {k : ℕ} (size : ∀ y, (fiber φ y).card = k) :
    Fintype.card Q = Fintype.card R * k := by
  have U : (univ : Finset Q) = univ.biUnion (fiber φ) := by
    ext x
    simp [fiber]
  have F : (univ : Finset R).toSet.PairwiseDisjoint (fiber φ) := by
    intro a _ b _ n
    exact disjoint_left.mpr fun _ l r => n ((mem_fiber.mp l).symm.trans (mem_fiber.mp r))
  rw [← card_univ,U,card_biUnion F,sum_const_nat (fun i _ => size i),card_univ]

variable [DecidableEq Q] {T : Bool → Perm Q} {B U V : Finset Q} {x : Q}

def blocks (T : Bool → Perm Q) (B : Finset Q) : Finset (Finset Q) :=
  univ.image (fun g : reach T => B.image g.val)

theorem mem_blocks : U ∈ blocks T B ↔ ∃ g ∈ reach T, B.image g = U := by
  constructor
  · intro l
    obtain ⟨g,_,rfl⟩ := mem_image.mp l
    exact ⟨_,g.property,rfl⟩
  · rintro ⟨g,i,rfl⟩
    exact mem_image.mpr ⟨⟨g,i⟩,mem_univ _,rfl⟩

theorem block_size (a : U ∈ blocks T B) : U.card = B.card := by
  obtain ⟨g,_,rfl⟩ := mem_blocks.mp a
  exact card_image_of_injective _ g.injective

theorem block_eq (piece : Jordan.Piece (reach T) B) (u : U ∈ blocks T B)
    (v : V ∈ blocks T B) (r : x ∈ U) (s : x ∈ V) : U = V := by
  apply eq_of_subset_of_card_le _ (by rw [block_size u,block_size v])
  obtain ⟨g,i,rfl⟩ := mem_blocks.mp u
  obtain ⟨f,j,rfl⟩ := mem_blocks.mp v
  obtain ⟨z,t,rfl⟩ := mem_image.mp r
  obtain ⟨w,q,d⟩ := mem_image.mp s
  have a : (f⁻¹*g) z ∈ B := by rw [Perm.mul_apply,← d,Perm.inv_apply_self]; exact q
  intro l m
  obtain ⟨y,h,rfl⟩ := mem_image.mp m
  exact mem_image.mpr ⟨_,piece _ ((reach T).mul_mem ((reach T).inv_mem j) i) _ t a _ h,by simp⟩

theorem place (tr : Jordan.Trans (reach T) univ) (ne : B.Nonempty) (x : Q) :
    ∃ U : blocks T B, x ∈ U.val := by
  obtain ⟨z,r⟩ := ne
  obtain ⟨g,i,v⟩ := tr z (mem_univ _) x (mem_univ _)
  exact ⟨⟨_,mem_blocks.mpr ⟨_,i,rfl⟩⟩,mem_image.mpr ⟨_,r,v⟩⟩

theorem move_block (T : Bool → Perm Q) (B : Finset Q) (a : Bool) (U : blocks T B) :
    U.val.image (T a) ∈ blocks T B := by
  obtain ⟨g,i,r⟩ := mem_blocks.mp U.property
  refine mem_blocks.mpr ⟨_,(reach T).mul_mem (generator_mem _ a) i,?_⟩
  rw [← r,image_image]
  rfl

def quotient (T : Bool → Perm Q) (B : Finset Q) (a : Bool) : Perm (blocks T B) :=
  Equiv.ofBijective (fun U => ⟨_,move_block T B a U⟩)
    (Finite.injective_iff_bijective.mp (by
      intro U V e
      have q : U.val.image (T a) = V.val.image (T a) := congrArg Subtype.val e
      apply Subtype.ext
      ext z
      simpa using (show T a z ∈ U.val.image (T a) ↔ T a z ∈ V.val.image (T a) by rw [q])))

theorem projection (tr : Jordan.Trans (reach T) univ) (ne : B.Nonempty)
    (piece : Jordan.Piece (reach T) B) :
    ∃ φ : Q → blocks T B, Carries T (quotient T B) φ ∧
      ∀ v, (fiber φ v).card = B.card := by
  choose φ h using place tr ne
  refine ⟨φ,?_,?_⟩
  · intro a x
    apply Subtype.ext
    exact block_eq piece (φ (T a x)).property (move_block T B a _) (h _)
      (mem_image_of_mem _ (h x))
  · intro v
    have e : fiber φ v = v.val := by
      ext x
      rw [mem_fiber]
      refine ⟨fun r => r ▸ h x,fun l => ?_⟩
      exact Subtype.ext (block_eq piece (φ x).property v.property (h x) l)
    rw [e,block_size v.property]

theorem imprimitive (tr : Jordan.Trans (reach T) univ)
    (no : ¬ Jordan.Primitive (reach T) univ) :
    ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R) (U : Bool → Perm R)
      (φ : Q → R) (k : ℕ), Carries T U φ ∧ 2 ≤ k ∧ 2 ≤ Fintype.card R ∧
      Fintype.card Q = Fintype.card R*k ∧ ∀ y, (fiber φ y).card = k := by
  have v : ¬ ∀ B ⊆ (univ : Finset Q), Jordan.Piece (reach T) B → 1 < B.card → B = univ :=
    fun h => no ⟨fun _ _ => subset_univ _,tr,h⟩
  push_neg at v
  obtain ⟨B,_,piece,k,ne⟩ := v
  obtain ⟨φ,h,f⟩ := projection tr (card_pos.mp (by omega)) piece
  have E := uniform_card f
  refine ⟨blocks T B,inferInstance,inferInstance,_,φ,B.card,h,k,?_,E,f⟩
  have t := card_lt_card (show B ⊂ (univ : Finset Q) from
    ⟨subset_univ _,fun j => ne (Subset.antisymm (subset_univ _) j)⟩)
  rw [card_univ,E] at t
  by_contra! u
  have a := Nat.mul_le_mul_right B.card (show Fintype.card (blocks T B) ≤ 1 by omega)
  omega

end Laws

end
end WSA
