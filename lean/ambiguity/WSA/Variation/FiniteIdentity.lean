import WSA.Variation.Bridge

/-! The exact finite reduction to h_T with a permutation power satisfying the cycle cutoff. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {q t s L : ℕ} {u v : Word}

def identityLength (q t s : ℕ) := hT q * s * q^(66*(t+1))

theorem lifted_cost (hq : 2 ≤ q) (l : q ≤ s) (a : Balanced u v)
    (b : u.length ≤ hT q * q^(56*(t+1))) :
    (forward q (spaceWord s u) (spaceWord s v) (spaceWord s u)).length ≤
      identityLength q t s := by
  let H := hT q * q^(56*(t+1))
  have g : 0 < H := Nat.mul_pos (hT_pos _) (pow_pos (by omega) _)
  have f : PowerBound q 5 3 := by
    exact (by decide : 5 ≤ 2^3).trans (Nat.pow_le_pow_left hq 3)
  have cost : PowerBound q (expand q * 5 * q^(56*(t+1))) (66*(t+1)) :=
    (((expand_bound hq).mul f).mul
      (show PowerBound q (q^(56*(t+1))) (56*(t+1)) from Nat.le_refl _)).raiseBy hq (by omega)
  have z : (spaceWord s u).length ≤ 5*H*s := by
    refine (space_le s u).trans ((Nat.add_le_add (Nat.add_le_add le_rfl
      (Nat.mul_le_mul_right _ b)) le_rfl).trans ?_)
    change s + H*(2*s+1)+s ≤ 5*H*s
    nlinarith [Nat.le_mul_of_pos_left s g,Nat.le_mul_of_pos_right H (by omega : 0 < s)]
  rw [len_forward q (a.space s).len]
  calc
    _ ≤ expand q * (5*H*s) := Nat.mul_le_mul_left _ z
    _ = hT q * s * (expand q * 5 * q^(56*(t+1))) := by unfold H; ring
    _ ≤ _ := Nat.mul_le_mul_left _ cost

theorem finite_identity (hq : 2 ≤ q) (ht : t ≤ q) (l : q ≤ s) (flat : Flattens q t s) :
    ∃ x y, Balanced x y ∧ x ≠ y ∧ x.length ≤ identityLength q t s ∧ PolyEq q x y := by
  obtain ⟨u,v,a,d,b,g⟩ := one_rotation hq ht
  have n : spaceWord s u ≠ spaceWord s v :=
    fun e => d (space_injective (by omega : 0 < s) e)
  exact ⟨_,_,(a.space s).forward q,forward_ne n q,lifted_cost hq l a b,
    (g.space flat l).forward⟩

theorem finite_padded (hq : 2 ≤ q) (ht : t ≤ q) (l : q ≤ s)
    (flat : Flattens q t s) (bound : identityLength q t s ≤ L) :
    ∃ x y, PairAt L x y ∧ PolyEq q x y ∧ q < min (p x y) (p y x) := by
  obtain ⟨u,v,a,d,b,g⟩ := finite_identity hq ht l flat
  have k := a.padAt d (b.trans bound)
  exact ⟨_,_,k,g.pad a L,(g.pad a L).lt_min k.diff⟩

end
end WSA
