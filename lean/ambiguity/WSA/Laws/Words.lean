import WSA.Deterministic.Minimum
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! Equal-length binary substitutions, evaluated by group multiplication from left to right. -/
namespace WSA
open ReversalCore Equiv Finset
open scoped Classical
noncomputable section

namespace Laws

variable {X Y M N : Type} [Monoid M] [Monoid N] {Q : Type}

def eval (T : X → M) (u : List X) : M := (u.map T).prod

@[simp] theorem eval_nil (T : X → M) : eval T [] = 1 := rfl

@[simp] theorem eval_cons (T : X → M) (a : X) (u : List X) :
    eval T (a::u) = T a * eval T u := rfl

@[simp] theorem eval_single (T : X → M) (a : X) : eval T [a] = T a := by simp

theorem eval_cat (T : X → M) (u v : List X) :
    eval T (u++v) = eval T u * eval T v := by simp [eval]

theorem eval_map (π : M →* N) (T : X → M) (u : List X) :
    π (eval T u) = eval (fun a => π (T a)) u := by
  induction u with
  | nil => simp
  | cons a u ih => rw [eval_cons,map_mul,ih,eval_cons]

theorem eval_flat (T : X → M) (F : Y → List X) (u : List Y) :
    eval T (u.flatMap F) = eval (fun a => eval T (F a)) u := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.flatMap_cons,eval_cat,ih,eval_cons]

theorem eval_same (T : Bool → M) (u : Word) (e : T false = T true) :
    eval T u = (T false)^u.length := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [eval_cons,ih,List.length_cons,pow_succ']
    cases a <;> simp [e]

theorem eval_run (T : Bool → Perm Q) (w : Word) (x : Q) :
    eval T w x = run (fun b => T b) w.reverse x := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [eval_cons,Perm.mul_apply,ih,List.reverse_cons,run_append]; rfl

theorem flat_size (F : X → List Y) {k : ℕ} (size : ∀ a, (F a).length ≤ k)
    (u : List X) : (u.flatMap F).length ≤ u.length * k := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (size a)

structure Code where
  word : Bool → Word
  len : ℕ
  same : ∀ a, (word a).length = len
  diff : word false ≠ word true

namespace Code
variable (A B : Code)

def act (T : Bool → M) (a : Bool) : M := eval T (A.word a)

def law (T : Bool → M) : Prop := A.act T false = A.act T true

theorem of_pair {u v : Word} (sz : u.length = v.length) (ne : u ≠ v) :
    ∃ C : Code, C.word false = u ∧ C.word true = v ∧ C.len = u.length :=
  ⟨⟨fun b => if b then v else u,u.length,by intro b; cases b; exact rfl; exact sz.symm,ne⟩,
    rfl,rfl,rfl⟩

theorem positive : 0 < A.len := by
  by_contra! h
  apply A.diff
  have v (b) := List.length_eq_zero_iff.mp ((A.same b).trans (Nat.eq_zero_of_le_zero h))
  rw [v false,v true]

theorem injective : Function.Injective A.word := by
  intro b c e
  cases b <;> cases c
  · rfl
  · exact (A.diff e).elim
  · exact (A.diff e.symm).elim
  · rfl

theorem size (u : Word) : (u.flatMap A.word).length = u.length * A.len := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,A.same,ih,add_comm]

theorem flat_inj : Function.Injective (fun w : Word => w.flatMap A.word) := by
  intro u v e
  change u.flatMap A.word = v.flatMap A.word at e
  have l := Nat.eq_of_mul_eq_mul_right A.positive
    ((A.size u).symm.trans ((congrArg List.length e).trans (A.size v)))
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons a u ih =>
    cases v with
    | nil => simp at l
    | cons b v =>
      rw [List.flatMap_cons,List.flatMap_cons] at e
      have q := A.injective (cat_left_eq ((A.same a).trans (A.same b).symm) e)
      subst b
      exact congrArg (List.cons a) (ih (List.append_cancel_left e) (Nat.succ.inj l))

def thenCode : Code where
  word a := (B.word a).flatMap A.word
  len := B.len * A.len
  same a := by rw [A.size,B.same]
  diff e := B.diff (A.flat_inj e)

theorem then_act (T : Bool → M) :
    (A.thenCode B).act T = B.act (A.act T) := by
  funext a
  exact eval_flat T A.word (B.word a)

theorem then_law (T : Bool → M) :
    (A.thenCode B).law T ↔ B.law (A.act T) := by
  unfold law
  rw [then_act]

theorem keep (T : Bool → M) (h : A.law T) : (A.thenCode B).law T := by
  rw [then_law]
  change eval (A.act T) (B.word false) = eval (A.act T) (B.word true)
  rw [eval_same _ _ h,eval_same _ (B.word true) h,B.same,B.same]

def Universal (n : ℕ) : Prop :=
  ∀ (Q : Type) [Fintype Q], Fintype.card Q ≤ n → ∀ T : Bool → Perm Q, A.law T

theorem shortest {n : ℕ} (h : A.Universal n) : hS n ≤ A.len := by
  refine hS_le ⟨(A.word false).reverse,(A.word true).reverse,by simp [A.same],
     by simp [A.same],fun e => A.diff (List.reverse_injective e),PermAction.iff_perms.mpr ?_⟩
  intro T x
  rw [← eval_run,← eval_run]
  exact congrArg (fun g : Perm (Fin n) => g x) (h _ (Fintype.card_fin n).le T)

end Code

end Laws

end
end WSA
