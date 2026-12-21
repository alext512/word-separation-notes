import WSA.Mean.Survivors
import WSA.Finite.Stable

/-! One common draw with the full weight conclusion on every eligible table. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Mean
open Matrix Cycles

/-- The selected word, the distribution that can produce it, and on each
complete table the scaled adjugate column, the annihilation, the fixed
column, and the ordinary counts on the surviving sites. -/
theorem realized {q : ℕ} (hq : 2 ≤ q) (t : ℕ) :
    ∃ W : Word, (trials (attempt q t) (3*q^2+1)).Gets W ∧
      0 < W.length ∧ W.length ≤ 16*q^12*(q^t)^2*(q+1)^t ∧
      ∀ (Q : Type) [Fintype Q], Fintype.card Q ≤ q → ∀ T : Tab Q, Strong T → EU T →
      ∀ P : Perm Q, Spins T P → PrimeCycles P t →
        Paper.OnRows T W ∧ (CompletePaths T →
          ∃ (j : Q) (r : Col Q), r = (denominator P : ℚ) • (1-step T P).adjugateᵀ j ∧
            Sharp T P q t r ∧ (∀ i, Settled T r i W) ∧
            (∀ u, act T (W++u) (act T W r) = act T W r) ∧
            (∀ x, 0 < act T W r x ↔ x ∈ Paper.active T W) ∧
            (∀ x ∈ Paper.active T W, ∀ y ∈ Paper.active T W, act T W r x = act T W r y) ∧
            (∀ u x, x ∈ Paper.active T W →
              ∑ y : Q with y ∈ Paper.active T W, val T (W++u) x y = 1)) := by
  obtain ⟨W,d,good⟩ := Labelled.all_tables q (attempt q t)
  obtain ⟨lo,hi⟩ := trials_size (attempt_size hq) d
  have lp : 0 < Labelled.times q := by unfold Labelled.times; omega
  refine ⟨W,d,(Nat.mul_pos lp (Nat.mul_pos (groups_pos hq t) (by omega))).trans_le lo,
    hi.trans (upper hq t),?_⟩
  intro Q _ size T st e P s c
  have a := good Q size T (eligible hq size ⟨P,s,c⟩ e st)
  by_cases m : CompletePaths T
  · obtain ⟨j,h⟩ := sharp_column s e st m c size (by omega)
    have b := h.standard s size (by omega)
    have l := Sample.settled_one s h.fixed b.drift st e a
    have z := l q
    refine ⟨z.on_rows s b size st,fun _ => ⟨j,_,rfl,h,l,z.returns s b.fixed size,
      Settled.supported b.pos,?_,z.sum_active s b size st⟩⟩
    exact fun x hx y hy => z.constant s b size st
      ((Paper.mem_active x).mp hx) ((Paper.mem_active y).mp hy)
  · have zero : val T W = 0 := by
      ext x y
      exact Nat.eq_zero_of_not_pos fun p => m (a x ⟨y,(support T W x y).mp p⟩).complete
    exact ⟨Paper.rows e (fun _ => zero) (fun u => (m u).elim),fun u => (m u).elim⟩

end Mean

end
end WSA
