import WSA.Deterministic.Minimum
import DFA.Transfer

/-! Equality with both exact Xu–Regan minima at every degree. -/
namespace WSA.References
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {Q : Type} {q : ℕ} {u v : Word}

theorem run_eq (T : Table Q) (w : Word) (x : Q) : run T w x = _root_.DFA.run T x w := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih => exact ih (T b x)

theorem transformation_iff :
    EqualAction (Fin q) u v ↔ _root_.DFA.TransformationLaw q u v := by
  constructor
  · intro h Q _ l T x
    obtain ⟨C,c⟩ := asCover Q
    rw [← run_eq,← run_eq,h.down C (c.le.trans l) T x]
  · intro h T x
    rw [run_eq,run_eq,h _ (Fintype.card_fin q).le T x]

theorem permutation_iff :
    PermAction (Fin q) u v ↔ _root_.DFA.PermutationLaw q u v := by
  constructor
  · intro h Q _ l T i x
    rw [← run_eq,← run_eq,h.down l T (fun b => (i b).1) x]
  · intro h T i x
    rw [run_eq,run_eq,h _ (Fintype.card_fin q).le T
      (fun b => Finite.injective_iff_bijective.mp (i b)) x]

theorem hT_eq (q : ℕ) : hT q = _root_.DFA.hT q := by
  apply le_antisymm
  · obtain ⟨u,v,d,a,b,h⟩ := _root_.DFA.shortest_transformation q
    exact hT_le ⟨u,v,a,b,d,transformation_iff.mpr h⟩
  · obtain ⟨u,v,a,b,d,h⟩ := hT_spec q
    exact Nat.find_min' (_root_.DFA.transformation_exists q)
      ⟨u,v,d,a,b,transformation_iff.mp h⟩

theorem hS_eq (q : ℕ) : hS q = _root_.DFA.hS q := by
  apply le_antisymm
  · obtain ⟨u,v,d,a,b,h⟩ := _root_.DFA.shortest_permutation q
    exact hS_le ⟨u,v,a,b,d,permutation_iff.mpr h⟩
  · obtain ⟨u,v,a,b,d,h⟩ := hS_spec q
    exact Nat.find_min' (_root_.DFA.permutation_exists q)
      ⟨u,v,d,a,b,permutation_iff.mp h⟩

theorem comparison (h : 2 ≤ q) :
    hS q ≤ hT q ∧ hT q ≤ q^(460*Nat.clog 2 q + 126) * hS q := by
  rw [hT_eq,hS_eq]
  exact _root_.DFA.pair_shortest_transfer h

theorem comparison_v1 (h : 2 ≤ q) :
    hS q ≤ hT q ∧ hT q ≤ q^(544*(Nat.clog 2 q+1)+2) * hS q := by
  rw [hT_eq,hS_eq]
  exact _root_.DFA.shortest_transfer h

end
end WSA.References
