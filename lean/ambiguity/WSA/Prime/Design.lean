import WSA.Prime.First
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Counting images of points and ordered pairs under transitive group actions. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Jordan

variable {Q : Type} [Fintype Q] [DecidableEq Q] {G : Subgroup (Perm Q)}
  {W U V : Finset Q} {x y z : Q} {g : Perm Q}

theorem Supported.sum (h : Supported G W) (i : g ∈ G) (f : Q → ℕ) :
    ∑ x ∈ W, f (g x) = ∑ x ∈ W, f x := by
  refine sum_bij (fun x _ => g x) (fun x a => h.mem i a)
    (fun _ _ _ _ r => g.injective r) ?_ (fun _ _ => rfl)
  exact fun y a => ⟨_,h.mem (G.inv_mem i) a,g.apply_symm_apply y⟩

theorem Supported.sum_erase (h : Supported G W) (i : g ∈ G) (f : Q → ℕ) (x : Q) :
    ∑ y ∈ W.erase x, f (g y) = ∑ y ∈ W.erase (g x), f y := by
  refine sum_bij (fun y _ => g y) ?_ (fun _ _ _ _ r => g.injective r) ?_ (fun _ _ => rfl)
  · intro y a
    obtain ⟨n,u⟩ := mem_erase.mp a
    exact mem_erase.mpr ⟨g.injective.ne n,h.mem i u⟩
  · intro y a
    obtain ⟨n,u⟩ := mem_erase.mp a
    exact ⟨_,mem_erase.mpr ⟨fun e => n (Perm.inv_eq_iff_eq.mp e),h.mem (G.inv_mem i) u⟩,
      g.apply_symm_apply y⟩

theorem Trans.send_pair (tr : Trans G W) (onSet : Supported G W) (two : Double G W)
    (a : x ∈ W) (b : y ∈ W.erase x) (r : z ∈ W) {w : Q} (s : w ∈ W.erase z) :
    ∃ k : G, k.val x = z ∧ k.val y = w := by
  obtain ⟨g,i,t⟩ := tr x a z r
  obtain ⟨e,l⟩ := mem_erase.mp b
  have m : g y ∈ W.erase z := mem_erase.mpr ⟨t ▸ g.injective.ne e,onSet.mem i l⟩
  obtain ⟨h,⟨j,f⟩,q⟩ := two z r _ m _ s
  exact ⟨⟨h*g,G.mul_mem j i⟩,by change h (g x) = z; rw [t,f],q⟩

theorem Trans.count (tr : Trans G W) (onSet : Supported G W) (a : x ∈ W) (f : Q → ℕ) :
    W.card * (∑ g : G, f (g.val x)) = Fintype.card G * ∑ i ∈ W, f i := by
  have t (i) (hi : i ∈ W) : (∑ g : G, f (g.val i)) = ∑ g : G, f (g.val x) := by
    obtain ⟨k,u,r⟩ := tr _ a _ hi
    refine Fintype.sum_equiv (Equiv.mulRight (⟨k,u⟩ : G)) _ _ (fun g => ?_)
    change f (g.val i) = f (g.val (k x))
    rw [r]
  rw [← sum_const_nat t,sum_comm,← card_univ]
  exact sum_const_nat fun g _ => onSet.sum g.property f

theorem Trans.pair_count (tr : Trans G W) (onSet : Supported G W) (two : Double G W)
    (a : x ∈ W) (b : y ∈ W.erase x) (f : Q → Q → ℕ) :
    W.card * (W.card - 1) * (∑ g : G, f (g.val x) (g.val y)) =
    Fintype.card G * ∑ i ∈ W, ∑ j ∈ W.erase i, f i j := by
  have t (i) (hi : i ∈ W) (j) (hj : j ∈ W.erase i) :
      (∑ g : G, f (g.val i) (g.val j)) = ∑ g : G, f (g.val x) (g.val y) := by
    obtain ⟨k,r,s⟩ := tr.send_pair onSet two a b hi hj
    refine Fintype.sum_equiv (Equiv.mulRight k) _ _ (fun g => ?_)
    change f (g.val i) (g.val j) = f (g.val (k.val x)) (g.val (k.val y))
    rw [r,s]
  have u (i) (hi : i ∈ W) :
      (∑ g : G, ∑ j ∈ W.erase i, f (g.val i) (g.val j)) =
      (W.card - 1) * ∑ g : G, f (g.val x) (g.val y) := by
    rw [sum_comm,sum_const_nat (t i hi),card_erase_of_mem hi]
  rw [mul_assoc,← sum_const_nat u,sum_comm,← card_univ]
  refine sum_const_nat fun g _ => ?_
  simp_rw [onSet.sum_erase g.property]
  exact onSet.sum g.property (fun i => ∑ j ∈ W.erase i, f i j)

theorem Trans.pairs (tr : Trans G W) (onSet : Supported G W) (two : Double G W)
    (sub : U ⊆ W) (f : Q → Q → ℕ) :
    W.card * (W.card - 1) *
        (∑ g : G, ∑ x ∈ U, ∑ y ∈ U.erase x, f (g.val x) (g.val y)) =
    U.card * (U.card - 1) *
        (Fintype.card G * ∑ i ∈ W, ∑ j ∈ W.erase i, f i j) := by
  rw [sum_comm,mul_sum, mul_assoc U.card]
  refine sum_const_nat fun i hi => ?_
  rw [sum_comm,mul_sum,← card_erase_of_mem hi]
  refine sum_const_nat fun j hj => tr.pair_count onSet two (sub hi) ?_ f
  exact mem_erase.mpr ⟨(mem_erase.mp hj).1,sub (mem_erase.mp hj).2⟩

omit [Fintype Q] in
theorem pair_formula (W : Finset Q) (f g : Q → ℕ) (s : ∀ i ∈ W, f i * g i = 0) :
    (∑ i ∈ W, ∑ j ∈ W.erase i, f i * g j) = (∑ i ∈ W, f i) * ∑ i ∈ W, g i := by
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum,← sum_erase_add _ (fun j => f i * g j) hi,s i hi,add_zero]

def mark (U : Finset Q) (x : Q) : ℕ := if x ∈ U then 1 else 0

omit [Fintype Q] in
theorem marks (U W : Finset Q) : (∑ i ∈ W, mark U i) = (W ∩ U).card := by
  simp only [mark,← sum_filter,sum_const_nat (m := 1) (fun _ _ => rfl),mul_one]
  rw [show W.filter (· ∈ U) = W ∩ U by ext; simp]

omit [Fintype Q] in
theorem mark_count (s : U ⊆ W) : (∑ i ∈ W, mark U i) = U.card := by
  rw [marks,inter_eq_right.mpr s]

omit [Fintype Q] in
theorem marked_pairs (A : U ⊆ W) (B : V ⊆ W) (dis : Disjoint U V) :
    (∑ i ∈ W, ∑ j ∈ W.erase i, mark U i * mark V j) = U.card * V.card := by
  rw [pair_formula,mark_count A,mark_count B]
  intro i _
  by_cases a : i ∈ U
  · simp [mark,disjoint_left.mp dis a]
  · simp [mark,a]

theorem Trans.single (tr : Trans G W) (onSet : Supported G W) (a : x ∈ W)
    (sub : U ⊆ W) :
    W.card * (∑ g : G, mark U (g.val x)) = Fintype.card G * U.card := by
  rw [tr.count onSet a (mark U),mark_count sub]

theorem Trans.star (tr : Trans G W) (onSet : Supported G W) (two : Double G W)
    (a : x ∈ W) (sub : U ⊆ W.erase x) (f : Q → Q → ℕ) :
    W.card * (W.card - 1) *
        (∑ g : G, ∑ y ∈ U, f (g.val x) (g.val y)) =
    U.card * (Fintype.card G * ∑ i ∈ W, ∑ j ∈ W.erase i, f i j) := by
  rw [sum_comm,mul_sum]
  exact sum_const_nat fun j hj => tr.pair_count onSet two a (sub hj) f

end Jordan

end
end WSA
