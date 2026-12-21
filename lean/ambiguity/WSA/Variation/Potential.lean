import WSA.Variation.Weight

/-! A bounded quadratic potential controls all changes, including in the presence of drift. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {Q : Type} [Fintype Q] {T : Tab Q} {f : Equiv.Perm Q} {r : Col Q} {q t : ℕ}

namespace Energy

def cap (q t : ℕ) := q * q^(16*(t+1))

def budget (q t : ℕ) := q * (cap q t)^2

def level (R x : ℚ) := 2*R*x - x*x

def squared (x y : ℚ) := (y-x)*(y-x)

theorem level_nonneg {x R : ℚ} (h : 0 ≤ x) (g : x ≤ R) : 0 ≤ level R x := by
  unfold level
  nlinarith

theorem level_le (x R : ℚ) : level R x ≤ R^2 := by
  unfold level
  nlinarith [sq_nonneg (R-x)]

theorem level_step {X : Type} {D : Draw X} {R x : ℚ} {v : X → ℚ}
    (l : x ≤ R) (h : D.avg v ≤ x) :
    D.avg (fun a => level R (v a)) + D.avg (fun a => squared x (v a)) ≤ level R x := by
  have g (a : X) : level R (v a) + squared x (v a) =
      level R x + (2*(R-x)) * (v a-x) := by unfold level squared; ring
  rw [← Draw.avg_add]
  simp_rw [g]
  rw [Draw.avg_add,Draw.avg_const,Draw.avg_smul,Draw.avg_sub,Draw.avg_const]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (by norm_num) (sub_nonneg.mpr l)) (sub_nonpos.mpr h))

def potential (T : Tab Q) (r : Col Q) (q t : ℕ) (u : Word) : ℚ :=
  ∑ i, level (cap q t) (act T u r i)

def change (T : Tab Q) (r : Col Q) (u : Word) (a : ℕ) : ℚ :=
  ∑ i, squared (act T u r i) (act T (u++turn a) r i)

theorem weight_le (w : Weight T f q t r) (e : EU T) (size : Fintype.card Q ≤ q)
    (u : Word) (i : Q) : act T u r i ≤ cap q t :=
  (le_abs_self _).trans (e.bounded_act size u w.bound i).le

theorem nonneg (w : Weight T f q t r) (e : EU T) (size : Fintype.card Q ≤ q)
    (u : Word) : 0 ≤ potential T r q t u := by
  have g : 0 ≤ r := fun i => (w.pos i).le
  exact Finset.sum_nonneg fun i _ =>
    level_nonneg (act_nonneg T u g i) (weight_le w e size u i)

theorem upper (size : Fintype.card Q ≤ q) (u : Word) (T : Tab Q) (r : Col Q) (t : ℕ) :
    potential T r q t u ≤ budget q t := by
  have g : (Fintype.card Q : ℚ) ≤ q := by exact_mod_cast size
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => level_le (act T u r i) (cap q t))).trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,budget,Nat.cast_mul,
    Nat.cast_pow] using mul_le_mul_of_nonneg_right g (sq_nonneg (cap q t : ℚ))

theorem change_nonneg (T : Tab Q) (r : Col Q) (u : Word) (a : ℕ) : 0 ≤ change T r u a :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem change_pos (w : Weight T f q t r) (e : EU T) (size : Fintype.card Q ≤ q)
    {u : Word} {a : ℕ} (g : act T u (act T (turn a) r) ≠ act T u r) :
    1 ≤ change T r u a := by
  rw [← Module.End.mul_apply,← act_cat] at g
  obtain ⟨i,h⟩ := Function.ne_iff.mp g
  have b := (e.bounded_act size (u++turn a) w.bound i).sub (e.bounded_act size u w.bound i)
  exact (b.sq (sub_ne_zero.mpr h)).trans
    (Finset.single_le_sum (f := fun i => squared (act T u r i) (act T (u++turn a) r i))
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ _))

theorem pays_change (w : Weight T f q t r) (e : EU T) (size : Fintype.card Q ≤ q)
    (u : Word) :
    (Rotation.sample q).avg (fun a => potential T r q t (u++turn a)) +
      (Rotation.sample q).avg (change T r u) ≤ potential T r q t u := by
  unfold potential change
  rw [Draw.avg_sum,Draw.avg_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  exact level_step (weight_le w e size u i)
    ((act_drift T q u r i).trans_le (act_mono T u w.drift i))

end Energy

end
end WSA
