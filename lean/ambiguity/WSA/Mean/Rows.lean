import WSA.Mean.Encoding

/-! Theorem 4 with the nonzero rows and products expressed as ordinary matrices. -/
namespace WSA
open ReversalCore
open scoped Classical
noncomputable section

namespace Paper

variable {Q : Type} [Fintype Q] {T : Tab Q} {W : Word}

def active (T : Tab Q) (W : Word) : Set Q := {x | ∃ y, val T W x y ≠ 0}

theorem mem_active (x : Q) : x ∈ active T W ↔ RowLive T W x := by
  simp only [active,Set.mem_setOf_eq,← Nat.pos_iff_ne_zero,support,RowLive]

theorem nonzero_products : CompletePaths T ↔ ∀ U, val T U ≠ 0 := by
  constructor
  · intro h U e
    obtain ⟨x,y,p⟩ := h U
    have g := (support T U x y).mpr p
    rw [e,Matrix.zero_apply] at g
    exact (lt_irrefl 0) g
  · intro h U
    by_contra n
    apply h U
    ext x y
    exact Nat.eq_zero_of_le_zero (le_of_not_gt fun p => n ⟨x,y,(support T U x y).mp p⟩)

theorem one_iff (h : EU T) (U : Word) (x y : Q) : val T U x y = 1 ↔ Path T U x y := by
  rw [h.indicator,indic_apply]
  by_cases a : Path T U x y <;> simp [a]

def OnRows (T : Tab Q) (W : Word) : Prop :=
  ((∃ U, val T U = 0) ↔ val T W = 0) ∧
  ((∀ U, val T U ≠ 0) →
    (active T W).Nonempty ∧
    (∀ U x, x ∈ active T W → ∃! y, val T (W++U) x y = 1 ∧ y ∈ active T W) ∧
    (∀ y, y ∉ active T W → ∀ z, val T W y z = 0))

theorem rows (h : EU T) (kill : ¬ CompletePaths T → val T W = 0)
    (det : CompletePaths T → DetOn T W) : OnRows T W := by
  constructor
  · constructor
    · rintro ⟨U,z⟩
      exact kill fun a => nonzero_products.mp a U z
    · exact fun z => ⟨W,z⟩
  · intro live
    have c := nonzero_products.mpr live
    obtain ⟨i,p⟩ := c W
    refine ⟨⟨i,(mem_active i).mpr p⟩,?_,?_⟩
    · intro U x g
      simp only [one_iff h,mem_active]
      exact det c U x ((mem_active x).mp g)
    · intro y n z
      by_contra e
      exact n ⟨z,e⟩

/-- No upper cap on the cycle budget is necessary. A single word works for all the
state spaces, including when several cycles have the same prime length. -/
theorem four (q : ℕ) (hq : 2 ≤ q) (t : ℕ) :
    ∃ W : Word, 0 < W.length ∧ W.length ≤ q^(16*(t+1)) ∧
      ∀ (Q : Type) [Fintype Q], Fintype.card Q ≤ q → ∀ T : Tab Q, Strong T → EU T →
        RotorClass T t → OnRows T W := by
  obtain ⟨W,p,b,g⟩ := Mean.simultaneous hq t
  have a : PowerBound q (16*q^12*(q^t)^2*(q+1)^t) (16*(t+1)) :=
    (Mean.sample_cost hq t).raiseBy hq (by omega)
  refine ⟨W,p,b.trans a,?_⟩
  intro Q _ size T st h r
  obtain ⟨kill,det⟩ := g Q size T st h r
  exact rows h kill det

end Paper

end
end WSA
