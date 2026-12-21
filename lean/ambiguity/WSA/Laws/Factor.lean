import WSA.Laws.Partition
import WSA.Laws.Primitive

/-! When both inputs induce one permutation on a quotient, use the candidate for each period separately. -/
namespace WSA
open ReversalCore Equiv Finset
open scoped Classical
noncomputable section

namespace Laws

variable {Q R : Type} [Fintype Q] [Fintype R] [DecidableEq R]
  {T : Bool → Perm Q} {U : Bool → Perm R} {φ : Q → R} {d n b r : ℕ}

omit [Fintype R] in
theorem Carries.cyclic (h : Carries T U φ) (k : ℕ) {y : R} (a : Bool)
    (e : (U a ^ k) y = y) :
    Closed (fun _ => T a ^ k) (fiber φ y) := by
  intro _ z w
  rw [mem_fiber] at w ⊢
  rw [h.powers,w,e]

omit [Fintype R] in
theorem Carries.local_power (h : Carries T U φ) (n : ℕ)
    (sm : ∀ y, (fiber φ y).card ≤ b) (k : ℕ) (x : Q) (a : Bool)
    (e : (U a ^ k) (φ x) = φ x) : (T a ^ (Cutoff.power n b * k)) x = x := by
  have t := h.cyclic k a e
  have v := small_order n (b := b) (show Fintype.card (fiber φ (φ x)) ≤ b by
    rw [Fintype.card_coe]; exact sm _) (restrict t false)
  rw [mul_comm,pow_mul]
  exact t.fix_pow false v x (mem_fiber.mpr rfl)

theorem Carries.common (h : Carries T U φ) (same : U false = U true)
    (cap : Fintype.card R ≤ n) (p : 0 < b) (sm : ∀ y, (fiber φ y).card ≤ b) :
    (trialCode (grid n b)).law T := by
  ext x
  let g := U false
  let k := Function.minimalPeriod g (φ x)
  let S := univ.filter (fun z => (g^k) (φ z) = φ z)
  have xs : x ∈ S := mem_filter.mpr ⟨mem_univ _,(Diameter.fixed_iff g _ _).mpr (dvd_refl _)⟩
  have eq (a : Bool) : U a = g := by cases a; rfl; exact same.symm
  have t : Closed T S := by
    intro a y l
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [h,eq,← Perm.mul_apply,((Commute.refl g).pow_left k).eq,Perm.mul_apply,(mem_filter.mp l).2]
  apply t.law _ x xs
  apply grid_law p (period_pos g (φ x)) (Function.minimalPeriod_le_card.trans cap)
  intro a
  ext z
  exact (t.map.powers a _ z).trans (h.local_power n sm k z.val a
    (by rw [eq]; exact (mem_filter.mp z.property).2))

omit [Fintype R] in
theorem Carries.fixed (h : Carries T U φ) (id : ∀ a, U a = 1)
    (sm : ∀ y, (fiber φ y).card ≤ d) {A : Code} (ok : A.Universal d) :
    A.law T := by
  ext x
  have cl : Closed T (fiber φ (φ x)) := by
    intro a z r
    rw [mem_fiber] at r ⊢
    rw [h,id,Perm.one_apply,r]
  exact cl.smaller ok (sm _) x (mem_fiber.mpr rfl)

theorem quotient_step (h : Diameter.Budget n r b) (q : Carries T U φ)
    (nr : 2 ≤ Fintype.card R) (nq : Fintype.card Q ≤ n)
    (size : Fintype.card Q = Fintype.card R * d) (big : 2 ≤ d)
    (f : ∀ y, (fiber φ y).card = d) (C : Code) {D : Code} (ok : D.Universal (n/2)) :
    (combine C D n b h.positive).law T := by
  let A := stage C n b h.positive
  have m : d ≤ n/2 := by
    have := Nat.mul_le_mul_right d nr
    omega
  have l : Fintype.card R ≤ n/2 := by
    have := Nat.mul_le_mul_left (Fintype.card R) big
    omega
  by_cases sm : Fintype.card R ≤ b
  · apply combine_keep
    rw [Code.then_law]
    exact (q.act A).fixed (fun a => by
      unfold A
      rw [stage_act,small_order n sm]) (fun y => (f y).le.trans m) ok
  have u : d ≤ b := by
    by_contra! e
    have t := Nat.mul_lt_mul_of_lt_of_lt (lt_of_not_ge sm) e
    have s := h.sqrt
    rw [sq] at s
    omega
  let F := A.thenCode D
  have w : F.law U := (A.then_law D U).mpr (ok R l (A.act U))
  have g : across.act (F.act U) false = across.act (F.act U) true := by
    unfold Code.law at w
    simp [across_act,w]
  rw [combine,Code.then_law,Code.then_act]
  exact ((q.act F).act across).common g (by omega) h.pos (fun y => (f y).le.trans u)

end Laws

end
end WSA
