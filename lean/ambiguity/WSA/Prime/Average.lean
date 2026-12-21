import WSA.Prime.Commutator
import Mathlib.Data.Finset.Max

/-! Average the internal edge count over powers using the square of the number of visits. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Jordan

variable {p m : ℕ} [Fact p.Prime] {Q : Type} [Fintype Q] [DecidableEq Q]
  {g : Perm Q} {I : Finset Q}

def visits (p : ℕ) [Fact p.Prime] (g : Perm Q) (I : Finset Q) (x : Q) : ℕ :=
  ∑ j : ZMod p, mark I (rot g j x)

omit [Fintype Q] in
theorem visits_shift (ord : g^p = 1) (I : Finset Q) (x : Q) (i : ZMod p) :
    visits p g I (rot g i x) = visits p g I x := by
  refine Fintype.sum_equiv (Equiv.addRight i) _ _ (fun j => ?_)
  change mark I (rot g j (rot g i x)) = mark I (rot g (j+i) x)
  rw [rot_add ord,Perm.mul_apply]

theorem turn_sum (ord : g^p = 1) (i : ZMod p) (f : Q → ℕ) :
    (∑ x ∈ g.support, f (rot g i x)) = ∑ x ∈ g.support, f x := by
  refine sum_bij (fun x _ => rot g i x) (fun _ a => (rot_support _ _ _).mpr a)
    (fun _ _ _ _ e => (rot g i).injective e) ?_ (fun _ _ => rfl)
  intro x a
  exact ⟨_,(rot_support g (-i) x).mpr a,by simp [rot_inv ord]⟩

theorem visits_total (ord : g^p = 1) (sub : I ⊆ g.support) :
    (∑ x ∈ g.support, visits p g I x) = p * I.card := by
  unfold visits
  rw [sum_comm]
  simp_rw [turn_sum ord _ (mark I),mark_count sub]
  simp [ZMod.card]

theorem visits_square (ord : g^p = 1) (sub : I ⊆ g.support) :
    (∑ x ∈ g.support, visits p g I x * visits p g I x) =
    p * ∑ i : ZMod p, internal (rot g i) I := by
  let f (x : Q) := mark I x * visits p g I x
  have t (x : Q) : visits p g I x * visits p g I x = ∑ i : ZMod p, f (rot g i x) := by
    simp_rw [f,visits_shift ord]
    conv_lhs =>
      lhs
      unfold visits
    rw [sum_mul]
  have z : (∑ x ∈ g.support, f x) = ∑ i : ZMod p, internal (rot g i) I := by
    have e : (∑ x ∈ g.support, f x) = ∑ x ∈ I, visits p g I x := by
      have u : g.support.filter (· ∈ I) = I :=
        Subset.antisymm (fun _ v => (mem_filter.mp v).2)
          (fun _ v => mem_filter.mpr ⟨sub v,v⟩)
      simp only [f,mark,ite_mul,one_mul,zero_mul,← sum_filter,u]
    rw [e]
    unfold visits
    rw [sum_comm]
    simp_rw [internal_sum]
  simp_rw [t]
  rw [sum_comm]
  simp_rw [turn_sum ord _ f,z]
  simp [ZMod.card]

theorem square_lower (p c : ℕ) : 4*p*c ≤ 4*(c*c)+p*p := by
  rcases le_total p (2*c) with h|h
  · obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le h
    nlinarith [congrArg (fun x : ℕ => x*x) e]
  · obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le h
    rw [e]
    nlinarith

theorem internal_average (ord : g^p = 1) (sub : I ⊆ g.support) :
    4*p*I.card ≤ 4*(∑ i : ZMod p, internal (rot g i) I) + p*g.support.card := by
  have t := sum_le_sum (s := g.support) (fun x _ => square_lower p (visits p g I x))
  rw [← mul_sum,visits_total ord sub,sum_add_distrib,← mul_sum,visits_square ord sub,
    sum_const_nat (m := p*p) (fun _ _ => rfl)] at t
  apply Nat.le_of_mul_le_mul_left _ (Fact.out : p.Prime).pos
  linarith only [t]

theorem power_choice (ord : g^p = 1) (sub : I ⊆ g.support)
    (size : g.support.card = m*p) :
    ∃ i : ZMod p, i ≠ 0 ∧ 4 * I.card ≤
      4 * internal (rot g i) I + g.support.card + 4*m := by
  let f (i : ZMod p) := internal (rot g i) I
  let U := (univ : Finset (ZMod p)).erase 0
  have n : U.Nonempty := ⟨1,mem_erase.mpr ⟨one_ne_zero,mem_univ _⟩⟩
  obtain ⟨i,u,v⟩ := exists_max_image U f n
  have t := sum_le_sum (s := U) v
  rw [sum_const_nat (m := f i) (fun _ _ => rfl)] at t
  have s : U.card ≤ p := by simpa [ZMod.card] using card_le_univ U
  have q : ∑ j : ZMod p, f j ≤ p*f i + m*p := by
    rw [← sum_erase_add _ _ (mem_univ (0 : ZMod p))]
    exact Nat.add_le_add (t.trans (Nat.mul_le_mul_right _ s))
      ((internal_card _ _).trans ((card_le_card sub).trans size.le))
  have a : 4*p*I.card ≤ 4*(∑ j : ZMod p, f j) + p*g.support.card := internal_average ord sub
  refine ⟨i,(mem_erase.mp u).1,?_⟩
  change 4*I.card ≤ 4*f i + g.support.card + 4*m
  apply Nat.le_of_mul_le_mul_left _ (Fact.out : p.Prime).pos
  linarith only [q,a]

end Jordan

end
end WSA
