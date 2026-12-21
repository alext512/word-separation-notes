import WSA.Finite.Segment
import WSA.Finite.Stable

/-! How the certified row invariant gives ordinary products, cofactor weights and every variation space. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Sample
open Finset Matrix Cycles

variable {Q : Type} [Fintype Q] {T : Tab Q} {w : Word} {S : Subject}

theorem det_iff (e : EU T) : DetOn T w ↔ Paper.OnRows T w := by
  refine ⟨fun h => Paper.rows e h.incomplete (fun _ => h),?_⟩
  intro h u i m
  by_cases a : ∀ v, val T v ≠ 0
  · have g := (h.2 a).2.1 u i ((Paper.mem_active i).mpr m)
    simpa only [Paper.one_iff e,Paper.mem_active] using g
  push_neg at a
  obtain ⟨j,p⟩ := m
  have t := (support _ _ _ _).mpr p
  rw [h.1.mp a,Matrix.zero_apply] at t
  exact False.elim (lt_irrefl _ t)

theorem Valid.det (h : Valid w S) : DetOn S.2 w :=
  (det_iff h.2.2.1).mpr h.2.2.2.2.1

theorem Valid.flag (h : Valid w S) (P : Perm (Fin S.1)) (s : Spins S.2 P)
    (r : Col (Fin S.1)) (f : Fixed P r) (d : Mean.step S.2 P *ᵥ r = r) (j : ℕ) :
    Settled S.2 r j w := by
  have t : driftMean S.2 14 r ≤ r := by
    rw [← Mean.action s (by rw [Fintype.card_fin]; exact h.1),d]
  exact settled_one s f t h.2.1 h.2.2.1 h.det.lasts j

theorem Valid.weight (h : Valid w S) (live : CompletePaths S.2) :
    ∃ (P : Perm (Fin S.1)) (i : Fin S.1) (r : Col (Fin S.1)),
      Spins S.2 P ∧ PrimeCycles P 3 ∧
      r = (denominator P : ℚ) • (1-Mean.step S.2 P).adjugateᵀ i ∧
      Mean.Sharp S.2 P 14 3 r ∧ ∀ j, Settled S.2 r j w := by
  obtain ⟨P,s,c⟩ := h.2.2.2.1
  obtain ⟨i,t⟩ := Mean.sharp_column s h.2.2.1 h.2.1 live c
    (by rw [Fintype.card_fin]; exact h.1 : Fintype.card (Fin S.1) ≤ 14) (by decide)
  exact ⟨P,i,_,s,c,rfl,t,h.flag P s _ t.fixed t.eigen⟩

theorem Valid.blank (h : Valid w S) (d : ¬ CompletePaths S.2) : val S.2 w = 0 :=
  h.det.incomplete d

end Sample

end
end WSA
