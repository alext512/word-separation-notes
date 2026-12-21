import WSA.Factors.Order

/-! Each nonidentity quotient uses one occurrence of an irreducible factor. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Factors

open Polynomial

variable {Q V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {m d : ℕ} {S : Module.End ℚ V} {s : Finset Q} {p : Q → ℚ[X]} {A B C : ℚ[X]}

theorem extract (pr : ∀ i ∈ s, Irreducible (p i)) (h : B ∣ C * ∏ i ∈ s, p i)
    (exc : ¬ B ∣ C) : ∃ i ∈ s, p i ∣ B := by
  induction s using Finset.induction_on with
  | empty => exact False.elim (exc (by simpa using h))
  | @insert i s hi ih =>
    by_cases g : p i ∣ B
    · exact ⟨i,mem_insert_self _ _,g⟩
    rw [prod_insert hi,mul_left_comm] at h
    have cp := (pr i (mem_insert_self _ _)).coprime_iff_not_dvd.mpr g
    obtain ⟨j,hj,e⟩ := ih (fun _ x => pr _ (mem_insert_of_mem x))
      (cp.symm.dvd_of_dvd_mul_left h)
    exact ⟨j,mem_insert_of_mem hj,e⟩

theorem consume (pr : ∀ i ∈ s, Irreducible (p i))
    (h : A * chi S ∣ (X-1)^m * ∏ i ∈ s, p i)
    (period : S^d = 1) (pos : 0 < d) (exc : S ≠ 1) :
    ∃ i ∈ s, A ∣ (X-1)^m * ∏ j ∈ s.erase i, p j := by
  obtain ⟨i,a,b⟩ := extract pr ((dvd_mul_left _ _).trans h)
    (fun e => exc (one_only e period pos))
  obtain ⟨r,k⟩ := b
  obtain ⟨w,z⟩ := h
  refine ⟨i,a,r*w,?_⟩
  apply mul_left_cancel₀ (pr i a).ne_zero
  rw [mul_left_comm,Finset.mul_prod_erase _ _ a,z,k]
  ring

end Factors

end
end WSA
