import WSA.Mean.Joint

/-! Two encodings with the exact draw law and explicit exponents. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Mean

open ReversalCore
variable {q t s : ℕ} {u v : Word}

theorem sample_cost (hq : 2 ≤ q) (t : ℕ) :
    PowerBound q (16*q^12*(q^t)^2*(q+1)^t) (16+4*t) := by
  have b := PowerBound.base q
  have a : PowerBound q 16 4 := Nat.pow_le_pow_left hq 4
  have g := ((a.mul (b.pow 12)).mul ((b.pow t).pow 2)).mul ((b.inc hq).pow t)
  exact g.raiseBy hq (by omega)

theorem first_encoding (hq : 2 ≤ q) (t : ℕ) :
    ∃ x y, Balanced x y ∧ x ≠ y ∧ x.length ≤ hT q * q^(26+4*t) ∧ AgreeRotor q t x y := by
  obtain ⟨w,_,b,r⟩ := simultaneous hq t
  obtain ⟨u,v,p,g⟩ := balanced_hT q
  have a := p.toBalanced.front w
  refine ⟨_,_,a.forward q,forward_ne (fun e => p.diff (front_injective w e)) q,?_,
    rotor_identity r g⟩
  rw [len_forward q a.len,front_len,p.left]
  have z : PowerBound q w.length (16+4*t) := b.trans (sample_cost hq t)
  have f := (PowerBound.two hq).mul (z.inc hq)
  have c := (expand_bound hq).mul (f.add (z.raiseBy hq (by omega)) hq)
  calc
    _ ≤ expand q * (2*hT q*(w.length+1) + hT q*w.length) := Nat.mul_le_mul_left _
      (Nat.add_le_add le_rfl (Nat.le_mul_of_pos_left _ (hT_pos _)))
    _ = hT q * (expand q * (2*(w.length+1)+w.length)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (c.raiseBy hq (by omega))

theorem second_cost (hq : 2 ≤ q) (l : q ≤ s) (a : Balanced u v)
    (b : u.length ≤ hT q * q^(26+4*t)) :
    (forward q (spaceWord s u) (spaceWord s v) (spaceWord s u)).length ≤
      hT q * s * q^(36+4*t) := by
  let H := hT q * q^(26+4*t)
  have g : 0 < H := Nat.mul_pos (hT_pos _) (pow_pos (by omega) _)
  have z : (spaceWord s u).length ≤ 5*H*s := by
    refine (space_le s u).trans ((Nat.add_le_add (Nat.add_le_add le_rfl
      (Nat.mul_le_mul_right _ b)) le_rfl).trans ?_)
    change s + H*(2*s+1)+s ≤ 5*H*s
    nlinarith [Nat.le_mul_of_pos_left s g,Nat.le_mul_of_pos_right H (by omega : 0 < s)]
  have c : PowerBound q 5 3 := (by decide : 5 ≤ 2^3).trans (Nat.pow_le_pow_left hq 3)
  have d := ((expand_bound hq).mul c).mul ((PowerBound.base q).pow (26+4*t))
  rw [len_forward q (a.space s).len]
  calc
    _ ≤ expand q * (5*H*s) := Nat.mul_le_mul_left _ z
    _ = hT q * s * (expand q * 5 * q^(26+4*t)) := by unfold H; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (d.raiseBy hq (by omega))

theorem both_encodings (hq : 2 ≤ q) (l : q ≤ s) (flat : Flattens q t s) :
    ∃ x y, Balanced x y ∧ x ≠ y ∧ x.length ≤ hT q * s * q^(36+4*t) ∧ PolyEq q x y := by
  obtain ⟨u,v,a,d,b,g⟩ := first_encoding hq t
  have n : spaceWord s u ≠ spaceWord s v :=
    fun e => d (space_injective (by omega : 0 < s) e)
  exact ⟨_,_,(a.space s).forward q,forward_ne n q,second_cost hq l a b,
    (g.space flat l).forward⟩

end Mean

end
end WSA
