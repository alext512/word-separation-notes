import WSA.Variation.Cutoff
import WSA.Variation.Bridge

/-! Powering a permutation leaves a small number of long prime cycles. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {Q : Type} [Fintype Q] {q b : ℕ} {f : Equiv.Perm Q}

theorem long_cycles (hb : 1 ≤ b) (size : Fintype.card Q ≤ q)
    (periods : ∀ i, f i ≠ i →
      (Function.minimalPeriod f i).Prime ∧ b < Function.minimalPeriod f i) : PrimeCycles f (q/b) := by
  let R := (Finset.univ.filter fun i => f i ≠ i).image (leader f)
  have leads (a : R) : leader f a.val = a.val :=
    by obtain ⟨i,_,e⟩ := Finset.mem_image.mp a.property; rw [← e,leader_id]
  have long (a : R) : b < Function.minimalPeriod f a.val := by
    obtain ⟨i,h,e⟩ := Finset.mem_image.mp a.property
    rw [← e,period_eq (leader_mem f i)]
    exact (periods i (Finset.mem_filter.mp h).2).2
  let g (v : R × Fin b) := f^[v.2.val] v.1.val
  have inj : Function.Injective g := by
    rintro ⟨i,x⟩ ⟨j,y⟩ e
    change f^[x.val] i.val = f^[y.val] j.val at e
    have ij : i = j := by
      have l := leader_eq (f := f) (x := i.val) (y := f^[x.val] i.val) ⟨x.val,rfl⟩
      have r := leader_eq (f := f) (x := j.val) (y := f^[y.val] j.val) ⟨y.val,rfl⟩
      rw [e,r,leads i,leads j] at l
      exact Subtype.ext l.symm
    subst j
    have z := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
      (x.isLt.trans (long i)) (y.isLt.trans (long i))).mp e
    rw [Fin.ext z]
  have gsize := (Fintype.card_le_of_injective g inj).trans size
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at gsize
  refine ⟨fun i a => (periods i a).1,R,(Nat.le_div_iff_mul_le hb).mpr gsize,?_⟩
  intro i h
  exact ⟨leader f i,Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩,
    (orbit_comm _ _ _).mpr (leader_mem f i)⟩

omit [Fintype Q] in
theorem periodic_power (f : Equiv.Perm Q) (i : Q) (s p : ℕ) :
    Function.IsPeriodicPt (f^s) p i ↔ Function.minimalPeriod f i ∣ s*p := by
  rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd]
  change ((⇑(f^s))^[p]) i = i ↔ f^[s*p] i = i
  rw [Perm.coe_pow,Function.iterate_mul]

theorem cutoff_flattens (hb : 1 ≤ b) (size : q ≤ b^2) :
    Flattens q (q/b) (Cutoff.power q b) := by
  intro Q _ card f
  let s := Cutoff.power q b
  apply long_cycles hb card
  intro i mov
  have n : ¬ Function.minimalPeriod f i ∣ s := by
    intro g
    have k : Function.IsPeriodicPt (f^s) 1 i :=
      (periodic_power f i s 1).mpr (by simpa using g)
    exact mov k
  obtain ⟨p,hp,l,v⟩ := Cutoff.remainder (period_pos _ _)
    (Function.minimalPeriod_le_card.trans card) size n
  letI : Fact p.Prime := ⟨hp⟩
  have r : Function.minimalPeriod (f^s) i = p :=
    Function.minimalPeriod_eq_prime ((periodic_power f i s p).mpr v) mov
  rw [r]
  exact ⟨hp,l⟩

end
end WSA
