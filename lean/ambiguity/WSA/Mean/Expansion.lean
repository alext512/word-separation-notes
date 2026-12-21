import WSA.Mean.Paths

/-! The adjugate formula by simple paths, including the coefficient of an added edge. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Mean

open Matrix
variable {Q : Type} [Fintype Q] [DecidableEq Q] {M : Matrix Q Q ℚ}

theorem adj_formula_aux (n : ℕ) (size : Fintype.card Q = n) (M : Matrix Q Q ℚ) (i j : Q) :
    (1-M).adjugate i j =
      ∑ xs ∈ simplePaths n i j, pathWeight M xs * remainder M xs := by
  induction n generalizing Q with
  | zero => exact False.elim ((Fintype.card_eq_zero_iff.mp size).false i)
  | succ n ih =>
    by_cases h : j=i
    · subst j
      rw [simplePaths,dif_pos rfl,sum_singleton,pathWeight,one_mul,remainder_one,adj_diag]
    let J : Rest i := ⟨j,h⟩
    change (1-M).adjugate i J.val =
      ∑ xs ∈ simplePaths (n+1) i J.val, pathWeight M xs * remainder M xs
    rw [adj_step,path_sum]
    apply sum_congr rfl
    intro k _
    rw [ih (Nat.succ.inj ((remove_card i).trans size)),mul_sum]
    apply sum_congr rfl
    intro t ht
    rw [remainder_prefix,prefix_weight M i k t (mem_simplePaths.mp ht).2.1,mul_assoc]

theorem adj_formula (M : Matrix Q Q ℚ) (i j : Q) :
    (1-M).adjugate i j =
      ∑ xs ∈ simplePaths (Fintype.card Q) i j, pathWeight M xs * remainder M xs :=
  adj_formula_aux _ rfl M i j

theorem coefficient (M : Matrix Q Q ℚ) (i j : Q) (t : ℚ) :
    let M' := M.updateRow j (M j + t • (Pi.single i (1:ℚ) : Q → ℚ))
    (1-M').det = (1-M).det - t * (1-M).adjugate i j := by
  have e : 1 - M.updateRow j (M j + t • (Pi.single i (1:ℚ) : Q → ℚ)) =
      (1-M).updateRow j ((1-M) j + (-t) • (Pi.single i (1:ℚ) : Q → ℚ)) := by
    ext x y
    by_cases h : x=j
    · subst x
      simp [Matrix.updateRow_apply]
      ring
    · simp [Matrix.updateRow_apply,h]
  dsimp only
  rw [e,Matrix.det_updateRow_add,Matrix.det_updateRow_smul,Matrix.updateRow_eq_self,
    Matrix.adjugate_apply,neg_mul]
  exact (sub_eq_add_neg _ _).symm

def atLength (M : Matrix Q Q ℚ) (d : ℕ) (xs : List Q) :=
  if xs.length = d+1 then pathWeight M xs else 0

omit [Fintype Q] [DecidableEq Q] in
theorem prefix_cost (M : Matrix Q Q ℚ) (i : Q) (k : Rest i) (t : List (Rest i))
    (h : t.head? = some k) (d : ℕ) :
    atLength M (d+1) (prefixVertex i t) = M i k.val * atLength (remove M i) d t := by
  rw [atLength,atLength,prefix_weight M i k t h]
  simp [prefixVertex,mul_ite]

theorem Good.length_aux (h : Good M) (n : ℕ) (size : Fintype.card Q = n) (i j : Q) (d : ℕ) :
    ∑ xs ∈ simplePaths n i j, atLength M d xs ≤ (M^d) i j := by
  induction n generalizing Q d with
  | zero => exact False.elim ((Fintype.card_eq_zero_iff.mp size).false i)
  | succ n ih =>
    by_cases e : j=i
    · subst j
      rw [simplePaths,dif_pos rfl,sum_singleton]
      cases d with
      | zero => simp [atLength,pathWeight]
      | succ d => simpa [atLength] using power_nonneg h.nn (d+1) i i
    let J : Rest i := ⟨j,e⟩
    change ∑ xs ∈ simplePaths (n+1) i J.val, atLength M d xs ≤ (M^d) i J.val
    rw [path_sum]
    cases d with
    | zero =>
      rw [pow_zero,Matrix.one_apply_ne (Ne.symm J.property)]
      apply le_of_eq
      apply sum_eq_zero
      intro k _
      apply sum_eq_zero
      intro t ht
      have g := (mem_simplePaths.mp ht).2.1
      cases t <;> simp [atLength,prefixVertex] at *
    | succ d =>
      apply le_trans _ (h.next i J d)
      apply sum_le_sum
      intro k _
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (ih (h.del i) (Nat.succ.inj ((remove_card i).trans size)) k J d) (h.nn _ _))
      rw [mul_sum]
      apply le_of_eq
      apply sum_congr rfl
      intro t ht
      exact prefix_cost M i k t (mem_simplePaths.mp ht).2.1 d

theorem Good.length_bound (h : Good M) (i j : Q) (d : ℕ) :
    ∑ xs ∈ simplePaths (Fintype.card Q) i j, atLength M d xs ≤ (M^d) i j :=
  h.length_aux _ rfl i j d

end Mean

end
end WSA
