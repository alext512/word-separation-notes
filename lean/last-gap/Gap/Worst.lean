import Gap.Result
import Mathlib.Data.Nat.Lattice
import Mathlib.Analysis.Asymptotics.Defs

/-! Maximum at each positive length, for either orientation convention.
The bound at zero uses the natural supremum of the empty set. -/
namespace WordSeparation.Gap
open Models Real Filter Asymptotics
universe u
noncomputable section

abbrev Test := ℕ → Bits → Bits → Prop

def unordered (R : Test) : Test := fun q x y => R q x y ∨ R q y x

def minima (R : Test) (n : ℕ) : Set ℕ :=
  {j | ∃ x y : Bits, x.length = n ∧ y.length = n ∧ x ≠ y ∧ IsLeast {q | R q x y} j}

def worst (R : Test) (n : ℕ) := sSup (minima R n)

def uniform_bound (R : Test) :=
  ∀ (n : ℕ) (x y : Bits), x.length = n → y.length = n → x ≠ y → R (states n) x y

theorem bounded_d : uniform_bound DLimit.{u} := fun _ _ _ a b d => (ordered a b d).1
theorem bounded_n : uniform_bound NLimit.{u} := fun _ _ _ a b d => (ordered a b d).2.1

variable {R : Test} {n : ℕ}

theorem bounded_either (h : uniform_bound R) : uniform_bound (unordered R) :=
  fun _ _ _ a b d => .inl (h _ _ _ a b d)

theorem upper (h : uniform_bound R) (n : ℕ) : states n ∈ upperBounds (minima R n) := by
  rintro _ ⟨x,y,a,b,d,l⟩
  exact l.2 (h _ _ _ a b d)

theorem has_minimum (h : uniform_bound R) (p : 0 < n) : (minima R n).Nonempty := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  let x := false :: List.replicate m false
  let y := true :: List.replicate m false
  have a : x.length = m+1 := by simp [x]
  have b : y.length = m+1 := by simp [y]
  have d : x ≠ y := by simp [x,y]
  obtain ⟨q,v,w⟩ := ReversalCore.least_nat (P:=fun j => R j x y) ⟨_,h _ _ _ a b d⟩
  exact ⟨q,x,y,a,b,d,v,fun _ e => w _ e⟩

theorem attained (h : uniform_bound R) (p : 0 < n) : IsGreatest (minima R n) (worst R n) := by
  have b : BddAbove (minima R n) := ⟨_,upper h n⟩
  exact ⟨Nat.sSup_mem (has_minimum h p) b,fun _ e => le_csSup b e⟩

theorem limit_worst (h : uniform_bound R) (n : ℕ) : worst R n ≤ states n := by
  by_cases e : (minima R n).Nonempty
  · exact csSup_le e (upper h n)
  rw [worst,Set.not_nonempty_iff_eq_empty.mp e]
  simp

theorem asymptotic (h : uniform_bound R) : (fun n => (worst R n:ℝ)) =O[atTop] rate := by
  refine isBigO_iff.mpr ⟨68292771840,Eventually.of_forall (fun n => ?_)⟩
  have p := sizeLog_pos n
  have z : 0 ≤ rate n := by unfold rate; positivity
  rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),Real.norm_eq_abs,abs_of_nonneg z]
  exact le_trans (by exact_mod_cast limit_worst h n) (quantitative n)

def sep := worst (unordered DLimit.{u})
def nsep := worst (unordered NLimit.{u})

theorem sep_bound : (fun n => (sep.{u} n:ℝ)) =O[atTop]
    (fun n : ℕ => (n:ℝ)^(1/4:ℝ) * (log (2*(n:ℝ)+2))^(19/4:ℝ)) :=
  asymptotic (bounded_either bounded_d.{u})

theorem nsep_bound : (fun n => (nsep.{u} n:ℝ)) =O[atTop]
    (fun n : ℕ => (n:ℝ)^(1/4:ℝ) * (log (2*(n:ℝ)+2))^(19/4:ℝ)) :=
  asymptotic (bounded_either bounded_n.{u})

theorem maxima (p : 0 < n) :
    IsGreatest (minima (unordered DLimit.{u}) n) (sep.{u} n) ∧
    IsGreatest (minima (unordered NLimit.{u}) n) (nsep.{u} n) :=
  ⟨attained (bounded_either bounded_d) p,attained (bounded_either bounded_n) p⟩

end
end WordSeparation.Gap
