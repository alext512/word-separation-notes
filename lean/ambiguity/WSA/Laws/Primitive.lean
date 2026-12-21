import WSA.Laws.Layers
import WSA.Prime.TwoPrimes

/-! The primitive-action branch of the permutation identity recurrence. -/
namespace WSA
open ReversalCore Equiv Finset
open scoped Classical
noncomputable section

namespace Laws

variable {Q : Type} [Fintype Q] [DecidableEq Q] {g : Perm Q} {x : Q}
  {n b r : ℕ} {T : Bool → Perm Q} {C : Code}

omit [DecidableEq Q] in
theorem small_order (n : ℕ) (sm : Fintype.card Q ≤ b) (g : Perm Q) :
    g ^ Cutoff.power n b = 1 := by
  ext x
  apply (Diameter.fixed_iff _ _ _).mpr
  have t := (Function.minimalPeriod_le_card (f := g) (x := x)).trans sm
  have d := period_pos g x
  exact (Cutoff.smooth d (t.trans (by nlinarith : b ≤ b^2))
    (fun p _ a => (Nat.le_of_dvd d a).trans t)).trans (dvd_mul_left _ _)

omit [DecidableEq Q] in
theorem large_period (h : Diameter.Budget n r b) (cap : Fintype.card Q ≤ n)
    (mv : (g^Cutoff.power n b) x ≠ x) :
    (Function.minimalPeriod (g^Cutoff.power n b) x).Prime ∧
      b < Function.minimalPeriod (g^Cutoff.power n b) x := by
  have u := mt (Diameter.fixed_iff g x _).mpr mv
  obtain ⟨p,hp,l,d⟩ := Cutoff.remainder (period_pos g x)
    (Function.minimalPeriod_le_card.trans cap) h.sqrt u
  letI : Fact p.Prime := ⟨hp⟩
  rw [Function.minimalPeriod_eq_prime ((periodic_power g x _ p).mpr d) mv]
  exact ⟨hp,l⟩

theorem primitive_order (h : Diameter.Budget n r b) (cap : Fintype.card Q ≤ n)
    (prim : Jordan.Primitive (reach T) univ) (little : ¬ alternatingGroup Q ≤ reach T)
    (i : g ∈ reach T) : ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ g^(Cutoff.power n b*d) = 1 := by
  let f := g ^ Cutoff.power n b
  by_cases all : ∀ x, f x = x
  · exact ⟨1,by decide,h.positive,by rw [mul_one]; ext x; exact all x⟩
  push_neg at all
  obtain ⟨x,v⟩ := all
  have m : f ∈ reach T := (reach T).pow_mem i _
  have s := Nat.sqrt_le_sqrt cap
  have z : 1000000 * (Nat.sqrt (Fintype.card Q) + 1) ≤ b := by
    have := h.prime
    omega
  obtain ⟨a,u⟩ := large_period h cap v
  refine ⟨Function.minimalPeriod f x,period_pos f x,Function.minimalPeriod_le_card.trans cap,?_⟩
  rw [pow_mul]
  ext y
  by_cases e : f y = y
  · exact Perm.pow_apply_eq_self_of_apply_eq_self e _
  obtain ⟨c,w⟩ := large_period h cap e
  have t := prim.unique_large little m z a c u w (Diameter.period_order f x) (Diameter.period_order f y)
  exact (Diameter.fixed_iff _ _ _).mpr t.symm.dvd

theorem combine_primitive (h : Diameter.Budget n r b) (cap : Fintype.card Q ≤ n)
    (prim : Jordan.Primitive (reach T) univ) (ok : Ready C n b) (D : Code) :
    (combine C D n b h.positive).law T := by
  by_cases sm : Fintype.card Q ≤ b
  · apply combine_keep
    apply Code.keep
    unfold Code.law
    rw [stage_act,stage_act,small_order n sm,small_order n sm]
  by_cases rich : alternatingGroup Q ≤ reach T
  · apply combine_keep
    apply Code.keep
    exact Code.keep _ _ T (ok Q cap (lt_of_not_ge sm) T rich)
  let A := (stage C n b h.positive).thenCode D
  have i : across.act (A.act T) false ∈ reach T := by
    rw [← A.then_act]
    exact eval_mem _ _
  obtain ⟨d,p,s,e⟩ := primitive_order h cap prim rich i
  rw [combine,Code.then_law,Code.then_act]
  exact grid_law h.pos p s (across_order e)

end Laws

end
end WSA
