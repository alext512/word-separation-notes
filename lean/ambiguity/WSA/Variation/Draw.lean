import WSA.Components
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Finite samples with multiplicity. All expectations use exact rational arithmetic. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

structure Draw (X : Type) where
  Ix : Type
  fin : Fintype Ix
  nz : Nonempty Ix
  pick : Ix → X

attribute [instance] Draw.fin Draw.nz

namespace Draw
variable {X Y Z : Type} {D : Draw X} {E : Draw Y} {f g : X → ℚ} {c : ℚ}

def certain (x : X) : Draw X := ⟨Unit,inferInstance,inferInstance,fun _ => x⟩
def uniform (X : Type) [Fintype X] [Nonempty X] : Draw X := ⟨X,inferInstance,inferInstance,id⟩

def map (D : Draw X) (f : X → Y) : Draw Y := ⟨D.Ix,D.fin,D.nz,f ∘ D.pick⟩

def zip (D : Draw X) (E : Draw Y) (f : X → Y → Z) : Draw Z :=
  ⟨D.Ix × E.Ix,inferInstance,inferInstance,fun i => f (D.pick i.1) (E.pick i.2)⟩

def avg (D : Draw X) (f : X → ℚ) : ℚ := (∑ i, f (D.pick i)) / (Fintype.card D.Ix : ℚ)

def Gets (D : Draw X) (x : X) : Prop := ∃ i, D.pick i = x

theorem gets (D : Draw X) (i : D.Ix) : D.Gets (D.pick i) := ⟨i,rfl⟩

theorem size_pos (D : Draw X) : (0:ℚ) < Fintype.card D.Ix :=
  by exact_mod_cast Fintype.card_pos

theorem avg_mul_size (D : Draw X) (f : X → ℚ) :
    D.avg f * (Fintype.card D.Ix : ℚ) = ∑ i, f (D.pick i) :=
  div_mul_cancel₀ _ D.size_pos.ne'

@[simp] theorem avg_const (D : Draw X) (c : ℚ) : D.avg (fun _ => c) = c := by
  apply (div_eq_iff D.size_pos.ne').mpr
  simp [mul_comm]

@[simp] theorem avg_certain (x : X) (f : X → ℚ) : (certain x).avg f = f x := by
  simp [avg,certain]

theorem avg_map (D : Draw X) (h : X → Y) (f : Y → ℚ) :
    (D.map h).avg f = D.avg (fun x => f (h x)) := rfl

theorem avg_zip (D : Draw X) (E : Draw Y) (h : X → Y → Z) (f : Z → ℚ) :
    (D.zip E h).avg f = D.avg (fun x => E.avg (fun y => f (h x y))) := by
  simp only [avg,zip,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,← Finset.sum_div]
  rw [mul_comm (Fintype.card D.Ix : ℚ),div_mul_eq_div_div]

theorem avg_congr (D : Draw X) (h : ∀ x, D.Gets x → f x = g x) :
    D.avg f = D.avg g := by
  unfold avg
  rw [Finset.sum_congr rfl (fun i _ => h _ (gets D i))]

theorem avg_mono (D : Draw X) (h : ∀ x, D.Gets x → f x ≤ g x) :
    D.avg f ≤ D.avg g := by
  apply div_le_div_of_nonneg_right _ D.size_pos.le
  exact Finset.sum_le_sum (fun i _ => h _ (gets D i))

theorem avg_le (h : ∀ x, D.Gets x → f x ≤ c) : D.avg f ≤ c :=
  (D.avg_mono (g := fun _ => c) h).trans_eq (D.avg_const _)

theorem le_avg (h : ∀ x, D.Gets x → c ≤ f x) : c ≤ D.avg f :=
  (D.avg_const c).symm.trans_le (D.avg_mono (f := fun _ => c) h)

theorem avg_add (D : Draw X) (f g : X → ℚ) :
    D.avg (fun x => f x + g x) = D.avg f + D.avg g := by
  simp only [avg,Finset.sum_add_distrib,add_div]

theorem avg_sub (D : Draw X) (f g : X → ℚ) :
    D.avg (fun x => f x - g x) = D.avg f - D.avg g := by
  simp only [avg,Finset.sum_sub_distrib,sub_div]

theorem avg_smul (D : Draw X) (c : ℚ) (f : X → ℚ) :
    D.avg (fun x => c * f x) = c * D.avg f := by
  simp only [avg,← Finset.mul_sum,mul_div_assoc]

theorem avg_sum (D : Draw X) {I : Type} [Fintype I] (f : X → I → ℚ) :
    D.avg (fun x => ∑ i, f x i) = ∑ i, D.avg (fun x => f x i) := by
  simp only [avg,← Finset.sum_div]
  rw [Finset.sum_comm]

theorem avg_strict (h : ∀ x, D.Gets x → f x ≤ g x) {x : X} (m : D.Gets x) (t : f x < g x) :
    D.avg f < D.avg g := by
  obtain ⟨i,rfl⟩ := m
  apply div_lt_div_of_pos_right _ D.size_pos
  exact Finset.sum_lt_sum (fun j _ => h _ (D.gets j)) ⟨i,Finset.mem_univ _,t⟩

theorem at_max (h : ∀ x, D.Gets x → f x ≤ c) (e : c ≤ D.avg f) {x : X} (m : D.Gets x) :
    f x = c := by
  refine le_antisymm (h x m) (le_of_not_gt (fun t => ?_))
  have g := avg_strict (g := fun _ => c) h m t
  rw [avg_const] at g
  exact (not_lt_of_ge e) g

theorem select (e : D.avg f ≤ c) : ∃ x, D.Gets x ∧ f x ≤ c := by
  by_contra! h
  obtain ⟨i⟩ := D.nz
  have g := avg_strict (f := fun _ => c) (g := f) (fun x m => (h x m).le)
    (D.gets i) (h _ (D.gets i))
  rw [avg_const] at g
  exact (not_lt_of_ge e) g

theorem hit (h : ∀ x, D.Gets x → 0 ≤ f x) {x : X} (m : D.Gets x) :
    f x ≤ Fintype.card D.Ix * D.avg f := by
  obtain ⟨i,rfl⟩ := m
  rw [mul_comm,avg_mul_size]
  exact Finset.single_le_sum (f := fun i => f (D.pick i))
    (fun j _ => h _ (D.gets j)) (Finset.mem_univ i)

end Draw

end
end WSA
