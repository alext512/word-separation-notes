import WSA.Finite.Unique

/-! Relabelling and adjoining sites with no incident edges preserve both finite criteria. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace FiniteTable
open Finset
variable {Q R : Type} {T : Tab Q} {U : Tab R} {e : Q ↪ R} {w : Word} {x y : R}

structure Extends (e : Q ↪ R) (T : Tab Q) (U : Tab R) : Prop where
  edges : ∀ b i j, U b (e i) (e j) ↔ T b i j
  inside : ∀ b i j, U b i j → ∃ k l, e k = i ∧ e l = j

theorem Extends.endpoints (a : Extends e T U) (v : w ≠ []) (p : Path U w x y) :
    ∃ k l, e k = x ∧ e l = y := by
  induction w generalizing x with
  | nil => contradiction
  | cons b w ih =>
    obtain ⟨z,t,h⟩ := p
    obtain ⟨i,j,r,s⟩ := a.inside b x z t
    by_cases g : w = []
    · subst w
      exact ⟨i,j,r,s.trans h⟩
    obtain ⟨_,l,_,u⟩ := ih g h
    exact ⟨i,l,r,u⟩

variable [Fintype Q] [Fintype R]

theorem Extends.product (a : Extends e T U) (w : Word) (i j : Q) :
    val U w (e i) (e j) = val T w i j := by
  induction w generalizing i with
  | nil => simp [Matrix.one_apply,e.injective.eq_iff]
  | cons b w ih =>
    rw [val_cons,val_cons,Matrix.mul_apply,Matrix.mul_apply]
    have z (x : R) (_ : x ∈ univ) (n : x ∉ univ.map e) :
        indic (U b) (e i) x * val U w x (e j) = 0 := by
      have m : ¬ U b (e i) x := by
        intro h
        obtain ⟨_,k,_,g⟩ := a.inside b _ _ h
        exact n (mem_map.mpr ⟨k,mem_univ _,g⟩)
      rw [indic_apply,if_neg m,zero_mul]
    rw [← sum_subset (subset_univ (univ.map e)) z,sum_map]
    exact sum_congr rfl fun k _ => by rw [indic_apply,indic_apply,a.edges,ih]

theorem Extends.reach (a : Extends e T U) (i j : Q) : Reach U (e i) (e j) ↔ Reach T i j := by
  refine exists_congr fun w => ?_
  rw [← support,← support,a.product]

omit [Fintype Q] in
theorem Extends.lift (a : Extends e T U) (h : 1 < val U w x y) :
    ∃ i j, e i = x ∧ e j = y := by
  apply a.endpoints _ ((support _ _ _ _).mp (by omega : 0 < val U w x y))
  rintro rfl
  rw [val_nil,Matrix.one_apply] at h
  split at h <;> omega

theorem Extends.eu (a : Extends e T U) : EU U ↔ EU T := by
  constructor
  · intro h w i j
    rw [← a.product]
    exact h _ _ _
  · intro h w x y
    by_contra! p
    obtain ⟨i,j,rfl,rfl⟩ := a.lift p
    rw [a.product] at p
    exact not_le_of_gt p (h _ _ _)

theorem Extends.within (a : Extends e T U) : Within U ↔ Within T := by
  constructor
  · intro h w i j b
    rw [← a.product]
    exact h _ _ _ ((a.reach _ _).mpr b)
  · intro h w x y b
    by_contra! p
    obtain ⟨i,j,rfl,rfl⟩ := a.lift p
    rw [a.product] at p
    exact not_le_of_gt p (h _ _ _ ((a.reach _ _).mp b))

end FiniteTable

end
end WSA
