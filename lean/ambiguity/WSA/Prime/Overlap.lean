import WSA.Prime.Deviation
import Mathlib.Data.Nat.Sqrt

/-! The overlap of a moved set with a suitable translate avoids multiples of the large prime. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Jordan

namespace Selection

variable {Q : Type} [DecidableEq Q] {W S U : Finset Q} {m p : ℕ}

def paint (U : Finset Q) (x : Q) : ℤ := 2 * (mark U x : ℤ) - 1

theorem signs (U : Finset Q) : Signed (paint U) := by
  intro x
  by_cases a : x ∈ U <;> simp [paint,mark,a]

theorem paint_sum (U S : Finset Q) (g : Perm Q) :
    (∑ i ∈ S, paint U (g i)) = 2 * ((S.image g ∩ U).card : ℤ) - S.card := by
  simp only [paint,sum_sub_distrib,← mul_sum,← Nat.cast_sum,marks_image,sum_const,
    nsmul_eq_mul,mul_one]

theorem balanced (u : U ⊆ W) (b : U.card = W.card / 2) :
    (∑ i ∈ W, paint U i) = 0 ∨ (∑ i ∈ W, paint U i) = -1 := by
  have t := paint_sum U W 1
  simp [inter_eq_right.mpr u] at t
  omega

theorem extra (s : S ⊆ U) (V : Finset Q) :
    (V ∩ S).card ≤ (V ∩ U).card ∧ (V ∩ U).card + S.card ≤ (V ∩ S).card + U.card := by
  have q : V ∩ S ⊆ V ∩ U := inter_subset_inter (Subset.refl _) s
  refine ⟨card_le_card q,?_⟩
  have sub : (V ∩ U) \ (V ∩ S) ⊆ U \ S := by
    intro x h
    obtain ⟨v,n⟩ := mem_sdiff.mp h
    obtain ⟨a,b⟩ := mem_inter.mp v
    exact mem_sdiff.mpr ⟨b,fun l => n (mem_inter.mpr ⟨a,l⟩)⟩
  have A := card_le_card sub
  have B := card_sdiff_add_card_eq_card q
  have C := card_sdiff_add_card_eq_card s
  omega

theorem scale {n b : ℕ} (size : m*p ≤ n) (pos : 0 < m)
    (large : 1000000*b ≤ p) : 64*(6*m+200)*(16*b) ≤ n := by
  have r : 6*m+200 ≤ 206*m := by omega
  calc
    _ ≤ 64*(206*m)*(16*b) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ r)
    _ ≤ m*(1000000*b) := by nlinarith
    _ ≤ m*p := Nat.mul_le_mul_left m large
    _ ≤ n := size

variable [Fintype Q] {G : Subgroup (Perm Q)}

theorem overlap (hw : Supported G W) (h : Multi G W 4)
    (s : S ⊆ W) (size : S.card = m*p) (pos : 0 < m)
    (half : 2*S.card ≤ W.card) (near : W.card < 2*S.card + 100)
    (large : 1000000 * (Nat.sqrt W.card + 1) ≤ p) :
    ∃ k ∈ G, 2 * (S ∩ S.image k).card + 6*m + 200 < S.card ∧
      S.card < 2 * (S ∩ S.image k).card + p := by
  let b := Nat.sqrt W.card + 1
  have big : 1000000*b ≤ p := large
  have bp : 0 < b := Nat.succ_pos _
  have ge : p ≤ S.card := by rw [size]; exact Nat.le_mul_of_pos_left p pos
  obtain ⟨U,l,u,c⟩ := exists_subsuperset_card_eq (n := W.card/2) s (by omega) (by omega)
  have mom := (signs U).moments hw h s (by omega) (by omega) half (balanced u c)
  have A : 256 * W.card ≤ (16*b)^2 := by
    have r : W.card < b^2 := Nat.lt_succ_sqrt' _
    nlinarith
  have B := scale (show m*p ≤ W.card by omega) pos big
  obtain ⟨k,v,w⟩ := mom.deviation (D := ((16*b : ℕ) : ℤ)) (k := ((6*m+200 : ℕ) : ℤ))
    (by omega) (by omega) (by omega) (by exact_mod_cast A) (by exact_mod_cast B)
  rw [paint_sum] at v w
  have t := extra l (S.image k.val)
  refine ⟨k.val,k.property,?_⟩
  rw [inter_comm S]
  omega

end Selection

end Jordan

end
end WSA
