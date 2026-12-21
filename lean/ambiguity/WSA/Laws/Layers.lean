import WSA.Laws.Seed
import WSA.Laws.Grid

/-! The power layer, one smaller identity, conjugate products and the positive candidate identity. -/
namespace WSA
open ReversalCore Equiv Finset
open scoped Classical
noncomputable section

namespace Laws

variable {M : Type} [Group M] {T : Bool → M} {n b r : ℕ}

theorem generator_mem (T : Bool → M) (x : Bool) : T x ∈ reach T :=
  Subgroup.subset_closure ⟨x,rfl⟩

theorem eval_mem (T : Bool → M) (w : Word) : eval T w ∈ reach T := by
  induction w with
  | nil => exact (reach T).one_mem
  | cons a w ih => exact (reach T).mul_mem (generator_mem _ _) ih

def powers (d : ℕ) (p : 0 < d) : Code where
  word a := List.replicate d a
  len := d
  same _ := List.length_replicate
  diff := by
    cases d with
    | zero => omega
    | succ k => simp [List.replicate_succ]

theorem powers_act (d : ℕ) (p : 0 < d) (T : Bool → M) (x : Bool) :
    (powers d p).act T x = T x ^ d := by simp [Code.act,powers,eval]

def across : Code where
  word a := [a,!a]
  len := 2
  same _ := rfl
  diff := by decide

theorem across_act (T : Bool → M) (x : Bool) : across.act T x = T x * T (!x) := by
  simp [Code.act,across]

theorem across_order {d : ℕ} (e : across.act T false ^ d = 1) :
    ∀ x, across.act T x ^ d = 1 := by
  intro x
  cases x
  · exact e
  · have q : across.act T true = T true * (across.act T false) * (T true)⁻¹ := by
      simp [across_act,← mul_assoc]
    rw [q,conj_pow,e,mul_one,mul_inv_cancel]

def stage (C : Code) (n b : ℕ) (h : 0 < n) :=
  C.thenCode (powers (Cutoff.power n b) (h.trans_le (Cutoff.power_ge _ _)))

def combine (C D : Code) (n b : ℕ) (h : 0 < n) :=
  (((stage C n b h).thenCode D).thenCode across).thenCode (trialCode (grid n b))

variable {C D : Code} {p : 0 < n}

theorem stage_act (C : Code) (b : ℕ) (p : 0 < n) (T : Bool → M) (x : Bool) :
    (stage C n b p).act T x = (C.act T x)^(Cutoff.power n b) := by
  rw [stage,Code.then_act,powers_act]

theorem combine_law :
    (combine C D n b p).law T ↔ (trialCode (grid n b)).law
      (across.act (D.act ((stage C n b p).act T))) := by
  rw [combine,Code.then_law,Code.then_act,Code.then_act]

theorem combine_keep (h : ((stage C n b p).thenCode D).law T) :
    (combine C D n b p).law T :=
  Code.keep _ _ T (Code.keep _ _ T h)

theorem combine_price (h : Diameter.Budget n r b) (price : C.len ≤ 2^(5000000*b))
    (D : Code) :
    (combine C D n b h.positive).len ≤ 2^(5000057*b) * D.len := by
  change _ * (2 * (D.len * (Cutoff.power n b * C.len))) ≤ _
  refine (Nat.mul_le_mul (grid_cost h) (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ b from h.pos))
    (Nat.mul_le_mul_left D.len (Nat.mul_le_mul (Cutoff.power_le h.pos h.sqrt) price)))).trans_eq ?_
  conv_rhs =>
    rw [show 5000057*b = 30*b+b+26*b+5000000*b by omega,pow_add,pow_add,pow_add]
  rw [mul_comm D.len]
  simp only [mul_assoc]

end Laws

end
end WSA
