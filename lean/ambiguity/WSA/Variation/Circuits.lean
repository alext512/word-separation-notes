import WSA.Variation.CorePerm
import Mathlib.Data.Nat.ModEq

/-! Disjoint simple cycles and the exclusion of unary excursions in §8. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Unary
open Function
variable {Q : Type} [Fintype Q] {T : Tab Q} {p r i j a b : ℕ} {u v : ℕ → Q} {x : Q}

/-- An infinite periodic parametrization of a simple cycle with marked start. -/
structure Circuit (T : Tab Q) (p : ℕ) (u : ℕ → Q) : Prop where
  pos : 0 < p
  step : ∀ i, T false (u i) (u (i+1))
  simple : ∀ i j, u i = u j ↔ Nat.ModEq p i j

omit [Fintype Q] in
theorem Circuit.walk (c : Circuit T p u) (i n : ℕ) : rp (T false) n (u i) (u (i+n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rp_succ',← Nat.add_assoc]
    exact ⟨_,ih,c.step _⟩

omit [Fintype Q] in
theorem Circuit.returns (c : Circuit T p u) (i n : ℕ) : u (i+n) = u i ↔ p ∣ n := by
  rw [c.simple,Nat.modEq_zero_iff_dvd.symm]
  constructor
  · intro l
    exact Nat.ModEq.add_left_cancel' i l
  · intro l
    exact (Nat.ModEq.refl i).add l

omit [Fintype Q] in
theorem Circuit.cyclic (c : Circuit T p u) (i : ℕ) : u i ∈ CyclicSites T := by
  have t := c.walk i p
  rw [(c.returns i p).mpr dvd_rfl] at t
  exact ⟨p,c.pos,t⟩

theorem exists_cycle (e : EU T) (h : x ∈ CyclicSites T) :
    ∃ p u, Circuit T p u ∧ u 0 = x := by
  obtain ⟨f,link⟩ := e.cyclic_perm
  let z : CyclicSites T := ⟨x,h⟩
  let u := fun n => (f^[n] z).val
  have p := period_pos f z
  refine ⟨minimalPeriod f z,u,⟨p,?_,?_⟩,rfl⟩
  · intro i
    apply (link (f^[i] z) (f^[i+1] z)).mpr
    rw [iterate_succ_apply']
  · intro i j
    rw [show u i = u j ↔ f^[i] z = f^[j] z from Subtype.ext_iff.symm,
      ← iterate_mod_minimalPeriod_eq (n := i),← iterate_mod_minimalPeriod_eq (n := j),
      iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt i p) (Nat.mod_lt j p)]
    rfl

theorem Circuit.segment (c : Circuit T p u) (e : EU T)
    (l : rp (T false) a (u i) x) (h : rp (T false) b x (u j)) :
    x = u (i+a) ∧ Nat.ModEq p (i+a+b) j := by
  have r := e.unary_bridge (c.cyclic _) (c.cyclic _) l h
  have z := e.cyclic_target (c.cyclic _) r (c.cyclic _) l (c.walk i a)
  refine ⟨z,(c.simple _ _).mp ?_⟩
  rw [z] at h
  exact e.cyclic_target (c.cyclic _) (c.cyclic _) (c.cyclic _) (c.walk _ _) h

theorem Circuit.meet (c : Circuit T p u) (d : Circuit T r v) (e : EU T) (h : u i = v j) :
    p = r ∧ ∀ n : ℕ, u (i+n) = v (j+n) := by
  have k (n : ℕ) : u (i+n) = v (j+n) := by
    have t := d.walk j n
    rw [← h] at t
    exact e.cyclic_target (c.cyclic _) (c.cyclic _) (d.cyclic _) (c.walk i n) t
  refine ⟨Nat.dvd_antisymm ((c.returns i r).mp ?_) ((d.returns j p).mp ?_),k⟩
  · rw [k,h,(d.returns j r).mpr dvd_rfl]
  · rw [← k,← h,(c.returns i p).mpr dvd_rfl]

theorem Circuit.route (c : Circuit T p u) (d : Circuit T r v) (e : EU T)
    (h : rp (T false) a (u i) (v j)) : p = r ∧ ∀ n : ℕ, u (i+a+n) = v (j+n) :=
  c.meet d e (e.cyclic_target (c.cyclic _) (c.cyclic _) (d.cyclic _) (c.walk i a) h)

end Unary

end
end WSA
