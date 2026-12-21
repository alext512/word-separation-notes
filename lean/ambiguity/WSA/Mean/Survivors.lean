import WSA.Mean.Rows

/-! Count surviving paths directly with the invariant column, as in frozen §7. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Settled
open Finset
variable {Q : Type} [Fintype Q] {T : Tab Q} {q t : ℕ} {w : Word} {r : Col Q}
  {P : Perm Q}

theorem supported (p : ∀ i, 0 < r i) (x : Q) :
    0 < act T w r x ↔ x ∈ Paper.active T w := by
  rw [Paper.mem_active]
  refine ⟨act_live,?_⟩
  rintro ⟨y,e⟩
  exact (p y).trans_le (act_path (show 0 ≤ r from fun i => (p i).le) e)

theorem returns (h : Settled T r q w) (s : Spins T P) (f : Fixed P r)
    (size : Fintype.card Q ≤ q) (u : Word) :
    act T (w++u) (act T w r) = act T w r := by
  rw [← Module.End.mul_apply,← act_cat,List.append_assoc,h.future s f size]

/-- Every path into a surviving state contributes the same strictly positive
weight. The ordinary row sum follows even without endpoint uniqueness. -/
theorem sum_active (h : Settled T r q w) (s : Spins T P) (p : Weight T P q t r)
    (size : Fintype.card Q ≤ q) (st : Strong T) (u : Word) (x : Q)
    (a : x ∈ Paper.active T w) :
    ∑ y : Q with y ∈ Paper.active T w, val T (w++u) x y = 1 := by
  have pos := (supported p.pos x).mpr a
  have eq (y : Q) : act T w r y = if y ∈ Paper.active T w then act T w r x else 0 := by
    split
    · rename_i b
      exact h.constant s p size st ((Paper.mem_active _).mp b) ((Paper.mem_active _).mp a)
    · rename_i b
      exact le_antisymm (le_of_not_gt (fun z => b ((supported p.pos y).mp z)))
        (act_nonneg _ _ (show 0 ≤ r from fun i => (p.pos i).le) y)
  have g := congrFun (h.returns s p.fixed size u) x
  rw [act_apply] at g
  conv_lhs at g =>
    arg 2
    ext y
    rw [eq y,mul_ite,mul_zero]
  rw [← sum_filter,← sum_mul] at g
  have u := mul_right_cancel₀ pos.ne' (g.trans (one_mul _).symm)
  exact_mod_cast u

omit [Fintype Q] in
theorem single {A : Finset Q} {f : Q → ℕ} (a : ∑ i ∈ A, f i = 1) :
    ∃! y, f y = 1 ∧ y ∈ A := by
  obtain ⟨y,m,e⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i ∈ A, f i ≠ 0 by omega)
  rw [← sum_erase_add _ _ m] at a
  refine ⟨y,⟨by omega,m⟩,?_⟩
  rintro z ⟨b,n⟩
  by_contra v
  have t := single_le_sum (f := f) (s := A.erase y)
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨v,n⟩)
  omega

theorem on_rows (h : Settled T r q w) (s : Spins T P) (p : Weight T P q t r)
    (size : Fintype.card Q ≤ q) (st : Strong T) : Paper.OnRows T w := by
  have live := h.lasts s p size
  refine ⟨⟨?_,fun a => ⟨w,a⟩⟩,?_⟩
  · rintro ⟨v,n⟩
    ext x y
    exact Nat.eq_zero_of_not_pos fun e => Paper.nonzero_products.mp
      (live x ⟨y,(support T w x y).mp e⟩).complete v n
  · intro l
    obtain ⟨x,g⟩ := Paper.nonzero_products.mpr l w
    refine ⟨⟨x,(Paper.mem_active x).mpr g⟩,?_,fun i hi j => by
      by_contra e
      exact hi ⟨j,e⟩⟩
    intro u i a
    simpa only [mem_filter,mem_univ,true_and] using single (h.sum_active s p size st u i a)

end Settled

end
end WSA
