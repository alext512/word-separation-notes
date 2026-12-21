import WSA.Variation.Polynomials

/-! A single nonzero projected orbit difference generates the entire prime constituent. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

open Polynomial
variable {Q : Type} [Fintype Q] {f : Equiv.Perm Q} {i j : Q} {U : Space Q}

theorem orbit_comm (f : Equiv.Perm Q) (i j : Q) : i ∈ orbit f j ↔ j ∈ orbit f i := by
  rw [← leader_iff,← leader_iff,eq_comm]

theorem period_eq (h : j ∈ orbit f i) :
    Function.minimalPeriod f j = Function.minimalPeriod f i := by
  obtain ⟨n,rfl⟩ := h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.minimalPeriod_apply
      (f.injective.mem_periodicPts (f^[n] i)),ih]

theorem orbit_short (h : j ∈ orbit f i) :
    ∃ a < Function.minimalPeriod f i, f^[a] i = j := by
  obtain ⟨n,rfl⟩ := h
  exact ⟨_,Nat.mod_lt n (period_pos f i),Function.iterate_mod_minimalPeriod_eq⟩

def maskOp (f : Equiv.Perm Q) (i : Q) : Op Q where
  toFun x j := if i ∈ orbit f j then x j else 0
  map_add' x y := by funext j; simp only [Pi.add_apply]; split <;> simp
  map_smul' c x := by funext j; simp only [Pi.smul_apply,RingHom.id_apply]; split <;> simp

def difference (f : Equiv.Perm Q) (i : Q) : Op Q :=
  (shiftOp f - 1) * maskOp f i

theorem mask_commute (f : Equiv.Perm Q) (i : Q) : Commute (shiftOp f) (maskOp f i) := by
  apply LinearMap.ext
  intro x
  funext j
  simp [maskOp,shiftOp,orbit_next]

theorem difference_commute (f : Equiv.Perm Q) (i : Q) :
    Commute (shiftOp f) (difference f i) :=
  ((Commute.refl _).sub_right (Commute.one_right _)).mul_right (mask_commute _ _)

theorem difference_apply (x : Col Q) (h : j ∈ orbit f i) :
    difference f i x j = x (f j) - x j := by
  have g := (orbit_comm f j i).mp h
  simp [difference,maskOp,shiftOp,orbit_next,g]

def orbitPoint (i : Q) : Col Q := Pi.single i 1

def coefficients (f : Equiv.Perm Q) (i : Q) (x : Col Q) : ℚ[X] :=
  ∑ a ∈ Finset.range (Function.minimalPeriod f i), monomial a (x (f.symm^[a] i))

theorem mask_poly (f : Equiv.Perm Q) (i : Q) (x : Col Q) :
    maskOp f i x = aeval (shiftOp f) (coefficients f i x) (orbitPoint i) := by
  funext j
  simp only [coefficients,map_sum,aeval_monomial,LinearMap.sum_apply,Finset.sum_apply,
    Module.End.mul_apply,Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,
    Module.End.one_apply,Pi.smul_apply,smul_eq_mul,shift_power_apply,orbitPoint,Pi.single_apply]
  by_cases h : i ∈ orbit f j
  · have g := period_eq h
    obtain ⟨a,ha,e⟩ := orbit_short h
    rw [g,Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr ha)]
    · have r : f.symm^[a] i = j := by
        rw [← e]
        exact f.left_inv.iterate a j
      simp [maskOp,h,e,r]
    · intro b hb ne
      have u : f^[b] j ≠ i := fun t => ne
        ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (Finset.mem_range.mp hb) ha).mp
          (t.trans e.symm))
      rw [if_neg u,mul_zero]
  · have z (n : ℕ) : f^[n] j ≠ i := fun t => h ⟨n,t⟩
    simp only [maskOp,LinearMap.coe_mk,AddHom.coe_mk,if_neg h,if_neg (z _),mul_zero,Finset.sum_const_zero]

theorem difference_poly (f : Equiv.Perm Q) (i : Q) (x : Col Q) :
    difference f i x = aeval (shiftOp f) (coefficients f i x)
      ((shiftOp f - 1) (orbitPoint i)) := by
  let S := shiftOp f
  have g : S-1 = aeval S ((X:ℚ[X])-1) := by simp
  rw [difference,Module.End.mul_apply,mask_poly,← Module.End.mul_apply,
    ← Module.End.mul_apply,g,← map_mul,← map_mul,mul_comm]

omit [Fintype Q] in
theorem point_period (f : Equiv.Perm Q) (i : Q) :
    (shiftOp f ^ Function.minimalPeriod f i) (orbitPoint i) = orbitPoint i := by
  funext j
  have h : f^[Function.minimalPeriod f i] j = i ↔ j = i := by
    have r : f^[Function.minimalPeriod f i] i = i := Function.isPeriodicPt_minimalPeriod f i
    exact ⟨fun m => f.injective.iterate _ (m.trans r.symm),by rintro rfl; exact r⟩
  simp only [shift_power_apply,orbitPoint,Pi.single_apply,h]

omit [Fintype Q] in
theorem point_ann (p : (Function.minimalPeriod f i).Prime) :
    aeval (shiftOp f) (cyclotomic (Function.minimalPeriod f i) ℚ)
      ((shiftOp f - 1) (orbitPoint i)) = 0 := by
  letI : Fact (Function.minimalPeriod f i).Prime := ⟨p⟩
  rw [← Module.End.mul_apply,cyclotomic_prime,map_sum]
  simp only [map_pow,aeval_X,geom_sum_mul,LinearMap.sub_apply,Module.End.one_apply,
    point_period,sub_self]

theorem orbit_generator (h : Invar (shiftOp f) U) (p : (Function.minimalPeriod f i).Prime)
    {x : Col Q} (m : x ∈ U) (nz : difference f i x ≠ 0) (y : Col Q) :
    ∃ z ∈ U, difference f i z = difference f i y := by
  have inv := h.image (difference_commute f i)
  have g : difference f i x ∈ U.map (difference f i) := Submodule.mem_map.mpr ⟨x,m,rfl⟩
  rw [difference_poly] at g nz
  have k := irreducible_generator inv (cyclotomic.irreducible_rat p.pos) (point_ann p) g nz
  rw [difference_poly f i y]
  exact Submodule.mem_map.mp (inv.poly (coefficients f i y) _ k)

end
end WSA
