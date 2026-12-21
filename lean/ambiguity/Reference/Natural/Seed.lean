import Reference.Natural.Diameter
import WSA.Laws.Seed
import DFA.NaturalInverse

/-! Use only the public unconditional inverse theorem for the natural alternating groups. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section
namespace Natural

open Laws
variable {n r b : ℕ}

theorem seed (budget : Diameter.Budget n r b) (large : 12 ≤ n) :
    ∃ C : Code, C.len ≤ 2^(5000000*b) ∧ Ready C n b := by
  have cap : Fintype.card Letter ≤ 2^r := by rw [alphabet]; exact large.trans budget.size
  obtain ⟨l,c,P,w,v⟩ := DFA.Bounds.natural_universal (28*b) cap
    (by omega : 10 ≤ n) budget.size
  have ok (Q : Type) [Fintype Q] [DecidableEq Q] (sm : Fintype.card Q ≤ n)
      (big : b < Fintype.card Q) (a : Letter → alternatingGroup Q)
      (gen : Subgroup.closure (Set.range a) = ⊤) :
      eval a (P zeros) = (a zeros)⁻¹ := by
    have d := budget.degree
    have local_ok (u : Letter → DFA.Ranking.A (Fintype.card Q))
        (g : Subgroup.closure (Set.range u) = ⊤) : DFA.Inverting.Correct u P :=
      v _ (by omega) sm u (natural_diameter budget (by simpa) (by simpa) g)
    exact DFA.Bounds.copy_inverse (reindex (Fintype.equivFin Q)) P a gen local_ok zeros
  obtain ⟨C,j,h⟩ := from_inverse _ ok
  refine ⟨C,j.trans ?_,h⟩
  rw [w]
  have low := budget.pos
  have s := budget.square_bits
  have e : 4592970*(r+1)^2 + 330*(28*b) + 3 ≤ 5000000*b := by omega
  have t := Nat.pow_le_pow_right (by decide : 0 < 2) e
  rw [pow_add _ _ 3] at t
  have u := Nat.one_le_two_pow (n := 4592970*(r+1)^2+330*(28*b))
  omega

end Natural
end
end WSA
