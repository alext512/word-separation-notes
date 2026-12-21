import WSA.Transport.Triples
import Mathlib.GroupTheory.Perm.Sign

/-! All even permutations, by reducing the support with two transpositions per step. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Transport

variable {α : Type} [Fintype α] [DecidableEq α] {q n : ℕ}

theorem smaller {p : Perm α} (d : p ≠ 1) :
    ∃ i : α, i ≠ p i ∧ (swap i (p i) * p).support.card < p.support.card := by
  obtain ⟨i,hi⟩ : ∃ i, i ≠ p i := by
    by_contra! h
    exact d (by ext i; exact (h i).symm)
  exact ⟨i,hi,Perm.card_support_swap_mul hi.symm⟩

omit [Fintype α] in
theorem lift_swap {f : α → ℕ} (u : Function.Injective f) (i j k : α) :
    swap (f i) (f j) (f k) = f (swap i j k) := by
  simp only [swap_apply_def, u.eq_iff]
  split_ifs <;> rfl

theorem even_aux (hq : 11 ≤ q) {u : α → ℕ} (du : ∀ i, DataSite q (u i))
    (inj : Function.Injective u) (p : Perm α) (e : p.sign = 1) (l : p.support.card ≤ n) :
    ∃ f, Short q (n * doubleCost q) f ∧ ∀ i, f (u i) = u (p i) := by
  induction n generalizing p with
  | zero =>
    have eq := Perm.support_eq_empty_iff.mp (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero l))
    subst p
    exact ⟨1,.one _ _,fun _ => rfl⟩
  | succ n ih =>
    by_cases d : p = 1
    · subst p
      exact ⟨1,.one _ _,fun _ => rfl⟩
    obtain ⟨i, hi, mi⟩ := smaller d
    let r := swap i (p i) * p
    have sr : r.sign = -1 := by rw [show r = swap i (p i) * p from rfl,Perm.sign_mul,Perm.sign_swap hi,e,mul_one]
    have ne : r ≠ 1 := by
      intro h
      rw [h,Perm.sign_one] at sr
      exact (by decide : (1:ℤˣ) ≠ -1) sr
    obtain ⟨j,hj,mj⟩ := smaller ne
    let s := swap j (r j) * r
    have ss : s.sign = 1 := by
      rw [show s = swap j (r j) * r from rfl,Perm.sign_mul,Perm.sign_swap hj,sr,neg_mul_neg,one_mul]
    have small : s.support.card ≤ n := Nat.le_of_lt_succ (mj.trans_le (mi.le.trans l))
    obtain ⟨g,b,c⟩ := ih s ss small
    have a := two_swaps hq (du i) (du (p i)) (inj.ne hi) (du j) (du (r j)) (inj.ne hj)
    refine ⟨_,(a.mul b).weaken (by rw [Nat.succ_mul,add_comm]),?_⟩
    intro k
    rw [Perm.mul_apply,c,Perm.mul_apply,lift_swap inj,lift_swap inj]
    change u ((swap i (p i)*swap j (r j)*s) k) = _
    have eq : swap i (p i)*swap j (r j)*s = p := by
      rw [mul_assoc,show s = swap j (r j) * r from rfl,← mul_assoc (swap j _),swap_mul_self,one_mul]
      rw [show r = swap i (p i) * p from rfl,← mul_assoc,swap_mul_self,one_mul]
    rw [eq]

def outsideCost (q : ℕ) := q * doubleCost q

/-- The six marker sites do not mix with the outside. The outside index starts at zero. -/
theorem even_permutation (hq : 11 ≤ q) (p : Perm (Fin (q-6))) (e : p.sign = 1) :
    ∃ w, List.length w ≤ outsideCost q ∧ Tight (binaryTable q) w front front ∧
      ∀ i : Fin (q-6), Rigid (binaryTable q) w (6+i.val) (6+(p i).val) := by
  let u : Fin (q-6) → ℕ := fun i => 6+i.val
  have du (i) : DataSite q (u i) := by unfold DataSite u; omega
  have iu : Function.Injective u := fun _ _ h => Fin.ext (Nat.add_left_cancel h)
  have size := Finset.card_le_univ p.support
  rw [Fintype.card_fin] at size
  obtain ⟨f,s,t⟩ := even_aux hq du iu p e (size.trans (Nat.sub_le q 6))
  obtain ⟨w,l,a,b⟩ := s.fwd.word
  refine ⟨w,l,a,fun i => ?_⟩
  have r := b _ (du i).1
  rw [t] at r
  exact r

end Transport

end
end WSA
