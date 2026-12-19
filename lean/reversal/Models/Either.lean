import Models.Costs

/-! The slide convention allows either answer on the pair. Ordered NFA
minima can differ. The exact-length maxima of the ratios still agree. -/
namespace WordSeparation.Models
open ReversalCore WordSeparation.Ratio
universe u

variable {a b : Word} {n L D d e : ℕ}

def dEither (a b : Word) (n : ℕ) :=
  IsLeast {k | DLimit.{u} k a b ∨ DLimit.{u} k b a} n

def nEither (a b : Word) (n : ℕ) :=
  IsLeast {k | NLimit.{u} k a b ∨ NLimit.{u} k b a} n

def eitherRatios (L : ℕ) : Set ℝ :=
  {z | ∃ (a b : Word) (D d : ℕ), a.length = L ∧ b.length = L ∧ a ≠ b ∧
    dEither.{u} a b D ∧ nEither.{u} a b d ∧ z = (D:ℝ)/d}

theorem swap_cost (h : IsD a b D) : IsD b a D :=
  ⟨h.1.symm,fun _ e => h.2 _ e.symm⟩

theorem either_d : dEither.{u} a b D ↔ IsD a b D := by
  constructor
  · intro h
    refine ⟨?_,fun _ hi => h.2 (.inl (d_equiv.mp hi))⟩
    rcases h.1 with h|h
    · exact d_equiv.mpr h
    · exact (d_equiv.mpr h).symm
  · intro h
    refine ⟨.inl (d_equiv.mp h.1),?_⟩
    rintro i (hi|hi)
    · exact h.2 i (d_equiv.mpr hi)
    · exact h.2 i (d_equiv.mpr hi).symm

theorem either_n (h : IsN a b d) (k : IsN b a e) : nEither.{u} a b (min d e) := by
  constructor
  · rcases le_total d e with l|l
    · rw [min_eq_left l]
      exact .inl (n_equiv.mp h.1)
    · rw [min_eq_right l]
      exact .inr (n_equiv.mp k.1)
  · rintro i (hi|hi)
    · exact (min_le_left _ _).trans (h.2 _ (n_equiv.mpr hi))
    · exact (min_le_right _ _).trans (k.2 _ (n_equiv.mpr hi))

theorem included : eitherRatios.{u} L ⊆ ratios.{u} L := by
  rintro _ ⟨a,b,D,d,p,q,h,m,k,rfl⟩
  have v := either_d.mp m
  rcases k.1 with left|right
  · have l : nmin.{u} a b d := ⟨left,fun _ z => k.2 (.inl z)⟩
    exact ⟨a,b,D,d,p,q,h,dmin_iff.mpr v,l,rfl⟩
  · have l : nmin.{u} b a d := ⟨right,fun _ z => k.2 (.inr z)⟩
    exact ⟨b,a,D,d,q,p,h.symm,dmin_iff.mpr (swap_cost v),l,rfl⟩

theorem greatest_either (p : 0 < L) :
    IsGreatest (eitherRatios.{u} L) (H L) := by
  have high := greatest.{u} p
  have top : ∀ z ∈ eitherRatios.{u} L, z ≤ H L :=
    fun _ e => high.2 (included e)
  refine ⟨?_,fun _ e => top _ e⟩
  obtain ⟨a,b,D,d,x,y,z,f,g,r⟩ := (H_spec p).1
  obtain ⟨_,e,_,h⟩ := ReversalCore.costs y x z.symm
  have member : (D:ℝ)/(min d e:ℕ) ∈ eitherRatios.{u} L :=
    ⟨a,b,D,min d e,x,y,z,either_d.mpr f,either_n g h,rfl⟩
  have pos : 0 < (↑(min d e):ℝ) := by exact_mod_cast lt_min g.positive h.positive
  have other : H L ≤ (D:ℝ)/(min d e:ℕ) := by
    rw [r]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) pos (by exact_mod_cast min_le_left d e)
  rw [le_antisymm other (top _ member)]
  exact member

end WordSeparation.Models
