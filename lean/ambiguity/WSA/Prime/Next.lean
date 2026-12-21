import WSA.Prime.Mixed

/-! Point stabilizers are primitive when a prime-order element fixes at least half the points. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Jordan

variable {p m : ℕ} [Fact p.Prime] {Q : Type} [Fintype Q] [DecidableEq Q]
  {G : Subgroup (Perm Q)} {W B : Finset Q} {x : Q} {g : Perm Q}

theorem Piece.mixed_limit (h : Piece (stop G x) B)
    (tr : Trans G W) (hw : Supported G W) (two : Double G W) (a : x ∈ W)
    (sub : B ⊆ W.erase x) (pos : 0 < B.card) (i : g ∈ G) (ord : g^p = 1)
    (v : g ≠ 1) (d : B.card < p) :
    4 * (B.card-1) * (resting W g).card ≤ (W.card-1)*B.card := by
  let f (y z : Q) := mark (resting W g) y * mark g.support z
  have t := tr.pairs hw two (sub.trans (erase_subset _ _)) f
  have r := tr.single hw a (hw _ i)
  have cap := sum_le_sum (s := (univ : Finset G)) (fun k _ => h.mixed i ord d k.property W)
  rw [← mul_sum,← mul_sum] at cap
  have q : (∑ l ∈ W, ∑ j ∈ W.erase l, f l j) = (resting W g).card * g.support.card :=
    marked_pairs (rest_sub W g) (hw _ i) (rest_dis W g)
  rw [q] at t
  have tt := Nat.mul_le_mul_left (W.card * (W.card - 1)) cap
  rw [mul_left_comm _ 4] at tt
  unfold f at t
  rw [t] at tt
  have swap (c : ℕ) : W.card * (W.card - 1) * (B.card * B.card * c) =
      (W.card - 1) * (B.card * B.card) * (W.card * c) := by ac_rfl
  rw [swap,r] at tt
  have nz : 0 < Fintype.card G * g.support.card * B.card :=
    Nat.mul_pos (Nat.mul_pos Fintype.card_pos
      (lt_trans Nat.zero_lt_one (Perm.one_lt_card_support_of_ne_one v))) pos
  apply Nat.le_of_mul_le_mul_left _ nz
  convert tt using 1 <;> ac_rfl

theorem Piece.edge_limit (h : Piece (stop G x) B)
    (tr : Trans G W) (hw : Supported G W) (two : Double G W) (a : x ∈ W)
    (sub : B ⊆ W.erase x) (pos : 0 < B.card) (i : g ∈ G) (ord : g^p = 1)
    (v : g ≠ 1) (size : g.support.card ≤ m*p) (d : m < B.card) :
    (resting W g).card ≤ B.card-1 := by
  let f (y z : Q) := mark (resting W g) y * mark g.support z
  have t := tr.star hw two a sub f
  have r := tr.pairs hw two (sub.trans (erase_subset _ _)) (Jordan.edge g)
  have cap := sum_le_sum (s := (univ : Finset G)) (fun k _ => h.edge i ord size d k.property W)
  have q : (∑ l ∈ W, ∑ j ∈ W.erase l, f l j) = (resting W g).card * g.support.card :=
    marked_pairs (rest_sub W g) (hw _ i) (rest_dis W g)
  rw [q] at t
  have tt := Nat.mul_le_mul_left (W.card * (W.card - 1)) cap
  unfold f at t
  rw [t,r,edge_sum (hw _ i)] at tt
  have nz : 0 < Fintype.card G * g.support.card * B.card :=
    Nat.mul_pos (Nat.mul_pos Fintype.card_pos
      (lt_trans Nat.zero_lt_one (Perm.one_lt_card_support_of_ne_one v))) pos
  apply Nat.le_of_mul_le_mul_left _ nz
  convert tt using 1 <;> ac_rfl

theorem Double.next (two : Double G W) (tr : Trans G W) (hw : Supported G W)
    (i : g ∈ G) (ord : g^p = 1) (v : g ≠ 1) (few : m < p)
    (size : g.support.card ≤ m*p) (half : 2*g.support.card ≤ W.card)
    (a : x ∈ W) : Primitive (stop G x) (W.erase x) := by
  refine ⟨hw.stop x,two _ a,?_⟩
  intro B sub h pos
  by_contra ne
  have bp : 0 < B.card := by omega
  have t := h.twice (two _ a) (hw.stop x) sub (card_pos.mp bp) ne
  rw [card_erase_of_mem a] at t
  have r := rest_card (hw _ i)
  by_cases d : B.card < p
  · have l := h.mixed_limit tr hw two a sub bp i ord v d
    have u : W.card - 1 < 2*(resting W g).card := by omega
    have w : 2*B.card ≤ 4*(B.card-1) := by omega
    have b := Nat.mul_le_mul_right (resting W g).card w
    have j := Nat.mul_lt_mul_of_pos_right u bp
    nlinarith only [b,j,l]
  · have l := h.edge_limit tr hw two a sub bp i ord v size (by omega)
    omega

end Jordan

end
end WSA
