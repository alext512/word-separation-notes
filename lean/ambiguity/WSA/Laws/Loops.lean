import WSA.Laws.Words
import Mathlib.Data.Fintype.Option

/-! Twelve short positive loops that generate the alternating subgroup in every large generating pair. -/
namespace WSA
open ReversalCore Equiv Finset
open scoped Classical
noncomputable section

namespace Laws

abbrev Parity := Bool × Bool
abbrev Letter := Parity × Option Bool

theorem alphabet : Fintype.card Letter = 12 := by
  simp [Letter,Parity,Fintype.card_prod,Fintype.card_option]

def shift (a b : Parity) : Parity := (a.1 ^^ b.1,a.2 ^^ b.2)
def inc (x : Bool) : Parity := (!x,x)

theorem shift_assoc : ∀ a b c, shift (shift a b) c = shift a (shift b c) := by decide
theorem shift_nil : ∀ a, shift a (false,false) = a := by decide
theorem shift_twice : ∀ a b, shift (shift a b) b = a := by decide
theorem shift_self : ∀ a, shift a a = (false,false) := by decide

def name (a : Parity) : Word :=
  (if a.1 then [false] else []) ++ (if a.2 then [true] else [])

def loop : Letter → Word
  | (a,none) => name a ++ name a
  | (a,some x) => name a ++ [x] ++ name (shift a (inc x))

theorem loop_len : ∀ i, (loop i).length ≤ 4 := by decide

def zeros : Letter := ((true,false),none)
def ones : Letter := ((false,true),none)

@[simp] theorem loop_zeros : loop zeros = [false,false] := rfl
@[simp] theorem loop_ones : loop ones = [true,true] := rfl

variable {M : Type} [Group M] (T : Bool → M)

def reach : Subgroup M := Subgroup.closure (Set.range T)
def loops : Subgroup M := Subgroup.closure (Set.range (fun i => eval T (loop i)))

theorem loop_mem (i : Letter) : eval T (loop i) ∈ loops T :=
  Subgroup.subset_closure ⟨i,rfl⟩

def Fits (g : M) (d : Parity) : Prop :=
  ∀ a : Parity, ∃ t ∈ loops T, eval T (name a)*g = t*eval T (name (shift a d))

theorem fits_one : Fits T 1 (false,false) := by
  intro a
  exact ⟨1,(loops T).one_mem,by rw [mul_one,one_mul,shift_nil]⟩

theorem fits_letter (x : Bool) : Fits T (T x) (inc x) := by
  intro a
  let b := shift a (inc x)
  have f := loop_mem T (a,some x)
  have h := loop_mem T (b,none)
  refine ⟨_,(loops T).mul_mem f ((loops T).inv_mem h),?_⟩
  rw [loop,loop,eval_cat,eval_cat,eval_cat,eval_single]
  change _ = _ * (eval T (name b)*eval T (name b))⁻¹ * eval T (name b)
  rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right,inv_mul_cancel_right]

variable {T} {g h : M} {d e : Parity}

theorem Fits.mul (u : Fits T g d) (v : Fits T h e) : Fits T (g*h) (shift d e) := by
  intro a
  obtain ⟨j,r,s⟩ := u a
  obtain ⟨k,t,q⟩ := v (shift a d)
  exact ⟨j*k,(loops T).mul_mem r t,by rw [← mul_assoc,s,mul_assoc,q,shift_assoc,mul_assoc]⟩

theorem Fits.inv (u : Fits T g d) : Fits T g⁻¹ d := by
  intro a
  obtain ⟨j,r,s⟩ := u (shift a d)
  rw [shift_twice] at s
  refine ⟨j⁻¹,(loops T).inv_mem r,?_⟩
  rw [eq_comm,inv_mul_eq_iff_eq_mul,← mul_assoc,← s,mul_inv_cancel_right]

theorem fits_generated (l : g ∈ reach T) : ∃ d, Fits T g d := by
  induction l using Subgroup.closure_induction with
  | mem g a =>
    obtain ⟨i,rfl⟩ := a
    exact ⟨_,fits_letter T i⟩
  | one => exact ⟨_,fits_one T⟩
  | mul g h _ _ ih jh =>
    obtain ⟨d,r⟩ := ih
    obtain ⟨e,s⟩ := jh
    exact ⟨_,r.mul s⟩
  | inv g _ ih =>
    obtain ⟨d,r⟩ := ih
    exact ⟨_,r.inv⟩

theorem square_loop (l : g ∈ reach T) : g*g ∈ loops T := by
  obtain ⟨d,r⟩ := fits_generated l
  obtain ⟨j,t,q⟩ := (r.mul r) (false,false)
  rw [shift_self,shift_nil] at q
  change 1 * (g*g) = j * 1 at q
  rw [one_mul,mul_one] at q
  exact q.symm ▸ t

variable {Q : Type} [Fintype Q] [DecidableEq Q] {a : Bool → Perm Q}

theorem loop_even (a : Bool → Perm Q) (i : Letter) : eval a (loop i) ∈ alternatingGroup Q := by
  rw [Perm.mem_alternatingGroup]
  rcases i with ⟨p,_|x⟩
  · rw [loop,eval_cat,map_mul,Int.units_mul_self]
  · have q : Perm.sign (eval a (name p)) * Perm.sign (a x) =
        Perm.sign (eval a (name (shift p (inc x)))) := by
      rcases p with ⟨_|_,_|_⟩ <;> cases x <;>
        simp [name,shift,inc,Int.units_mul_self,mul_assoc]
      · exact mul_comm _ _
      · rw [mul_left_comm,Int.units_mul_self,mul_one]
    rw [loop,eval_cat,eval_cat,eval_single,map_mul,map_mul,q,Int.units_mul_self]

theorem loop_top (h : alternatingGroup Q ≤ reach a) : alternatingGroup Q ≤ loops a := by
  rw [← Perm.closure_three_cycles_eq_alternating,Subgroup.closure_le]
  intro f v
  have t : f.IsThreeCycle := v
  have e : f^3 = 1 := t.orderOf ▸ pow_orderOf_eq_one f
  have r : f*f ∈ reach a := h (t.isThreeCycle_sq.mem_alternatingGroup)
  have w := square_loop r
  rwa [← mul_assoc,← pow_two,← pow_succ,e,one_mul] at w

def markLetters (a : Bool → Perm Q) (i : Letter) : alternatingGroup Q :=
  ⟨eval a (loop i),loop_even a i⟩

theorem loop_generates (h : alternatingGroup Q ≤ reach a) :
    Subgroup.closure (Set.range (markLetters a)) = ⊤ := by
  let π := (alternatingGroup Q).subtype
  have t : (Subgroup.closure (Set.range (markLetters a))).map π = loops a := by
    rw [MonoidHom.map_closure,← Set.range_comp]
    rfl
  rw [eq_top_iff]
  intro x _
  have m := loop_top h x.property
  rw [← t] at m
  obtain ⟨k,s,e⟩ := m
  exact (show k = x from Subtype.ext e) ▸ s

end Laws

end
end WSA
