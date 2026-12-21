import WSA.Diameter.Order
import WSA.Diameter.Cycles

/-! A power of a short prescribed permutation that moves at most one quarter of the points. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Diameter

variable {p k a d r n : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] {g : Perm Q}

theorem isolated (hp : p.Prime) (m : p^k ∣ p*a) (w : d ∣ p*a) (n : ¬ d ∣ a) :
    p^k ∣ d := by
  obtain ⟨j,e⟩ := w
  have t : ¬ p ∣ j := by
    rintro ⟨u,rfl⟩
    rw [mul_left_comm] at e
    exact n ⟨u,Nat.eq_of_mul_eq_mul_left hp.pos e⟩
  rw [e] at m
  exact ((hp.coprime_iff_not_dvd.mpr t).pow_left k).dvd_of_dvd_mul_right m

theorem isolated_power (hp : p.Prime) (hk : 0 < k) (s : p^k ∣ orderOf g) :
    ∃ a : ℕ, 0 < a ∧ a ≤ orderOf g ∧ g^a ≠ 1 ∧
      (g^a).support ⊆ hits (Function.minimalPeriod g) (p^k) := by
  obtain ⟨a,e⟩ := (dvd_pow_self p hk.ne').trans s
  have v := orderOf_pos g
  have u : 0 < a := Nat.pos_of_mul_pos_left (e ▸ v : 0 < p*a)
  have size := Nat.mul_lt_mul_of_pos_right hp.one_lt u
  refine ⟨a,u,by omega,fun t => ?_,fun x l => mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  · have c := Nat.le_of_dvd u (orderOf_dvd_of_pow_eq_one t)
    omega
  · apply isolated hp (e ▸ s) (e ▸ period_order g x)
    exact fun m => Perm.mem_support.mp l ((fixed_iff _ _ _).mpr m)

theorem sparse_power (cap : Fintype.card Q ≤ n) (non : 0 < Fintype.card Q)
    (scale : n ≤ 2^r) (pr : 0 < r)
    (x : Pins (8*r) ↪ Q) (ok : ∀ i, g (x i) = x (advance (8*r) i)) :
    ∃ a : ℕ, 0 < a ∧ a ≤ orderOf g ∧ g^a ≠ 1 ∧ 4*(g^a).support.card ≤ Fintype.card Q := by
  obtain ⟨p,k,t,v,h,s⟩ := rare_prime (period_pos g)
    (fun _ => Function.minimalPeriod_le_card.trans cap) non scale pr
  obtain ⟨a,u,b,d,c⟩ := isolated_power t v (pins_order x ok _ (pow_pos t.pos _) h)
  exact ⟨a,u,b,d,(Nat.mul_le_mul_left 4 (card_le_card c)).trans s⟩

end Diameter

end
end WSA
