import Mathlib.Logic.Equiv.Basic

/-! Complete an injective relation on a list of cells, preserving the
complement pointwise. Only finite products of transpositions are needed. -/
namespace WordSeparation.Gap
open Equiv

variable {α : Type} {R : α → α → Prop} {xs : List α}

structure Moves (xs : List α) (R : α → α → Prop) : Prop where
  dom : ∀ {x y}, R x y → x ∈ xs
  ran : ∀ {x y}, R x y → y ∈ xs
  deterministic : ∀ {x y z}, R x y → R x z → y=z
  injective : ∀ {x y z}, R x z → R y z → x=y

theorem stays {f : Perm α} (fixed : ∀ x ∉ xs, f x = x) (x : α) : f x ∈ xs ↔ x ∈ xs := by
  constructor
  · intro h
    by_contra n
    exact n ((fixed x n) ▸ h)
  intro h
  by_contra n
  exact n (by rw [f.injective (fixed (f x) n)]; exact h)

theorem complete_moves (m : Moves xs R) :
    ∃ f : Perm α, (∀ x ∉ xs, f x = x) ∧ ∀ x y, R x y → f x = y := by
  classical
  have aux (ys : List α) :
      ∃ f : Perm α, (∀ x ∉ xs, f x = x) ∧ ∀ x ∈ ys, ∀ y, R x y → f x = y := by
    induction ys with
    | nil => exact ⟨Equiv.refl _,fun _ _ => rfl,by simp⟩
    | cons x ys ih =>
      obtain ⟨f,fix,old⟩ := ih
      by_cases h : ∃ y, R x y
      · obtain ⟨y,e⟩ := h
        have mx := (stays fix x).2 (m.dom e)
        have my := m.ran e
        refine ⟨f.trans (swap (f x) y),?_,?_⟩
        · intro z nz
          change swap (f x) y (f z) = z
          rw [fix z nz]
          exact swap_apply_of_ne_of_ne (by rintro rfl; contradiction) (by rintro rfl; contradiction)
        intro z mz v r
        change swap (f x) y (f z) = v
        by_cases a : z = x
        · subst z
          rw [swap_apply_left,m.deterministic e r]
        have b := old z ((List.mem_cons.mp mz).resolve_left a) v r
        rw [swap_apply_of_ne_of_ne (fun eq => a (f.injective eq)) ?_,b]
        intro eq
        rw [b] at eq
        rw [eq] at r
        exact a (m.injective r e)
      refine ⟨f,fix,?_⟩
      intro z mz v r
      rcases List.mem_cons.mp mz with eq|u
      · subst z
        exact False.elim (h ⟨v,r⟩)
      exact old z u v r
  obtain ⟨f,fix,h⟩ := aux xs
  exact ⟨f,fix,fun x y e => h x (m.dom e) y e⟩

end WordSeparation.Gap
