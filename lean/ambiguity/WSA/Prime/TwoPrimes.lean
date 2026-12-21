import WSA.Prime.Alternating

/-! A primitive group with two distinct large prime divisors in one element order contains the alternating group. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Jordan

variable {p r b : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] {g f : Perm Q}
  {G : Subgroup (Perm Q)}

omit [DecidableEq Q] in
theorem extract_power (prime : p.Prime) (d : p ∣ orderOf g) :
    ∃ a : ℕ, (g^a)^p = 1 ∧ g^a ≠ 1 := by
  obtain ⟨a,e⟩ := d
  have n := orderOf_pos g
  have u : 0 < a := Nat.pos_of_mul_pos_left (e ▸ n : 0 < p*a)
  refine ⟨a,by rw [← pow_mul,mul_comm,← e,pow_orderOf_eq_one],?_⟩
  intro v
  have t := Nat.le_of_dvd u (orderOf_dvd_of_pow_eq_one v)
  have f := Nat.mul_lt_mul_of_pos_right prime.one_lt u
  omega

theorem joint_small [Fact p.Prime] [Fact r.Prime] (diff : p ≠ r)
    (ord : g^p = 1) (power : f^r = 1) (e : g*f = f*g) (big : Fintype.card Q < p*r)
    (v : g ≠ 1) :
    2*g.support.card < Fintype.card Q ∨ 2*f.support.card < Fintype.card Q := by
  have cp := (Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : r.Prime)).mpr diff
  let I := g.support ∩ f.support
  have left : p ∣ I.card := prime_dvd ord inter_subset_left (by
    intro x u
    obtain ⟨a,b⟩ := mem_inter.mp u
    exact mem_inter.mpr ⟨Perm.apply_mem_support.mpr a,comm_closed (comm_one.mpr e) b⟩)
  have right : r ∣ I.card := prime_dvd power inter_subset_right (by
    intro x u
    obtain ⟨a,b⟩ := mem_inter.mp u
    exact mem_inter.mpr ⟨comm_closed (comm_one.mpr e.symm) a,Perm.apply_mem_support.mpr b⟩)
  have zero : I.card = 0 := by
    by_contra! h
    exact (not_le.mpr big) ((Nat.le_of_dvd (Nat.pos_of_ne_zero h)
      (cp.mul_dvd_of_dvd_of_dvd left right)).trans (card_le_univ I))
  have C := card_union_add_card_inter g.support f.support
  change _ + I.card = _ at C
  have B := card_le_univ (g.support ∪ f.support)
  by_contra! q
  have same : g.support.card = f.support.card := by omega
  have D := cp.mul_dvd_of_dvd_of_dvd (prime_support_dvd ord)
    (show r ∣ g.support.card by rw [same]; exact prime_support_dvd power)
  exact (not_le.mpr big) ((Nat.le_of_dvd (lt_trans Nat.zero_lt_one
    (Perm.one_lt_card_support_of_ne_one v)) D).trans (card_le_univ _))

theorem Primitive.two_primes (h : Primitive G univ) (i : g ∈ G)
    (size : 1000000 * (Nat.sqrt (Fintype.card Q) + 1) ≤ b)
    (P : p.Prime) (R : r.Prime) (l : b < p) (u : b < r)
    (a : p ∣ orderOf g) (c : r ∣ orderOf g) (diff : p ≠ r) :
    alternatingGroup Q ≤ G := by
  letI : Fact p.Prime := ⟨P⟩
  letI : Fact r.Prime := ⟨R⟩
  have big : Fintype.card Q < p*r := by
    have d := Nat.lt_succ_sqrt' (Fintype.card Q)
    rw [sq] at d
    exact d.trans_le (Nat.mul_le_mul (by omega) (by omega))
  obtain ⟨j,o,v⟩ := extract_power P a
  obtain ⟨k,t,w⟩ := extract_power R c
  rcases joint_small diff o t (by rw [← pow_add,← pow_add,add_comm]) big v with left|right
  · exact h.alternating (G.pow_mem i j) o v left (by omega)
  · exact h.alternating (G.pow_mem i k) t w right (by omega)

theorem Primitive.unique_large (h : Primitive G univ) (small : ¬ alternatingGroup Q ≤ G)
    (i : g ∈ G) (size : 1000000 * (Nat.sqrt (Fintype.card Q) + 1) ≤ b)
    (P : p.Prime) (R : r.Prime) (l : b < p) (u : b < r)
    (a : p ∣ orderOf g) (c : r ∣ orderOf g) : p = r :=
  Classical.byContradiction fun diff => small (h.two_primes i size P R l u a c diff)

end Jordan

end
end WSA
