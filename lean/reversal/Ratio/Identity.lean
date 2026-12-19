import Ratio.Maximum

/-! The two notions of a shortest permutation identity agree.
One quantifies over Fin n, the other over every type of cardinality at most n. -/
namespace WordSeparation.Ratio
open ReversalCore

variable {E : Type} {n k : ℕ} {u v : Word}

theorem run_agrees (T : Table E) (x : E) (w : Word) :
    DFA.run T x w = run T w x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (T a x)

theorem lift_table [Fintype E] (x : E) (l : Fintype.card E ≤ n)
    (T : Table E) (h : ∀ a, Function.Bijective (T a)) :
    ∃ (f : E → Fin n) (U : Table (Fin n)), Function.Injective f ∧ (∀ b, Perm (U b)) ∧
      ∀ b y, f (T b y) = U b (f y) := by
  classical
  let f : E → Fin n := fun y => Fin.castLE l (Fintype.equivFin E y)
  have inj : Function.Injective f := by
    intro a b eq
    exact (Fintype.equivFin E).injective (Fin.ext (congrArg (@Fin.val n) eq))
  haveI : Nonempty E := ⟨x⟩
  let g := Function.invFun f
  have gf : ∀ y, g (f y) = y := Function.leftInverse_invFun inj
  have each (b : Bool) : ∃ U : Fin n → Fin n, Perm U ∧ ∀ y, f (T b y) = U (f y) := by
    let a := fun i => f (T b (g i))
    have closed : ∀ z, Set.range f z → Set.range f (a z) := fun _ _ => ⟨_,rfl⟩
    have one : ∀ z w, Set.range f z → Set.range f w → a z = a w → z = w := by
      rintro _ _ ⟨z,rfl⟩ ⟨w,rfl⟩ eq
      unfold a at eq
      rw [gf,gf] at eq
      exact congrArg f ((h b).1 (inj eq))
    obtain ⟨U,perm,e⟩ := extend_perm (numbers n) (Set.range f) a closed one
    refine ⟨U,perm,fun y => ?_⟩
    rw [e (f y) ⟨y,rfl⟩]
    unfold a
    rw [gf]
  exact ⟨f,fun b => Classical.choose (each b),inj,
    fun b => (Classical.choose_spec (each b)).1,fun b => (Classical.choose_spec (each b)).2⟩

theorem same_law : Identity n u v ↔ u ≠ v ∧ u.length = v.length ∧ DFA.PermutationLaw n u v := by
  constructor
  · intro h
    refine ⟨h.diff,h.len,?_⟩
    intro E inst l T perm x
    obtain ⟨f,U,inj,p,step⟩ := lift_table x l T perm
    rw [run_agrees,run_agrees]
    apply inj
    rw [run_hom T U f step,run_hom T U f step,h.law U p]
  · rintro ⟨d,l,h⟩
    refine ⟨d,l,?_⟩
    intro T p x
    rw [← run_agrees,← run_agrees]
    exact h (Fin n) (by simp) T p x

theorem same_length : HasIdentity n k ↔ DFA.AtLength (DFA.PermutationLaw n) k := by
  constructor
  · rintro ⟨a,b,h,l⟩
    exact ⟨a,b,h.diff,l,h.len.symm.trans l,(same_law.mp h).2.2⟩
  · rintro ⟨a,b,d,l,m,h⟩
    exact ⟨a,b,same_law.mpr ⟨d,l.trans m.symm,h⟩,l⟩

theorem same_minimum (n : ℕ) : hS n = DFA.hS n := by
  classical
  exact Nat.le_antisymm ((hS_spec n).2 _ (same_length.mpr (DFA.shortest_permutation n)))
    (Nat.find_min' (DFA.permutation_exists n) (same_length.mp (hS_spec n).1))

end WordSeparation.Ratio
