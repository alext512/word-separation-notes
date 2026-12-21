import WSA.Diameter.Scale
import DFA.SmallSupport

/-! A subexponential symmetric diameter bound for large natural alternating actions. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section
namespace Natural

open DFA.DiameterProof DFA.Sampling
variable {n r b : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] {S : Set (Perm Q)}

set_option exponentiation.threshold 700 in
theorem natural_cost (budget : Diameter.Budget n r b) (sm : Fintype.card Q ≤ n)
    (big : b < Fintype.card Q) (rich : Rich S) :
    ∀ v ∈ alternatingGroup Q, DFA.Sampling.Cost S (2^(28*b)) v := by
  have room := budget.pins.trans big.le
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Diameter.Pins (8*r)) ≤ Fintype.card Q by omega)
  obtain ⟨g,c,e⟩ := rich.represent x ((Diameter.advance (8*r)).toEmbedding.trans x) room
  have pos := (Nat.zero_le _).trans_lt big
  obtain ⟨a,u,w,t,h⟩ := Diameter.sparse_power (g := g) sm pos budget.size budget.bits x e
  have d := w.trans (Diameter.order_bound g budget.positive sm budget.size budget.bits
    budget.pos budget.square)
  intro v m
  have f := small_support rich (budget.degree.trans big.le)
    (Nat.mul_pos (pow_pos pos _) u) (c.pow a) t (by omega) v m
  exact f.weaken (budget.factor sm d)

theorem natural_diameter (budget : Diameter.Budget n r b) (sm : Fintype.card Q ≤ n)
    (big : b < Fintype.card Q) {U : Set (alternatingGroup Q)} (gen : Subgroup.closure U = ⊤) :
    DFA.Sampling.Diameter U (2^(28*b)) := by
  let π := (alternatingGroup Q).subtype
  have rich : Rich (π '' U) := by
    unfold Rich
    rw [← MonoidHom.map_closure,gen]
    exact fun x h => ⟨⟨x,h⟩,Subgroup.mem_top _,rfl⟩
  intro v
  obtain ⟨w,t,e⟩ := lift_one π (natural_cost budget sm big rich v.val v.property)
  have f : w = v := Subtype.ext e
  exact f ▸ t

end Natural
end
end WSA
