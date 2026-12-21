import WSA.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A useful repeated run gives exponential growth along one arithmetic progression. -/
namespace WSA
open ReversalCore
open scoped Classical
noncomputable section

variable {Q : Type} {T : Tab Q} {A : ReversalCore.NFA Q} {i j k : Q}
  {u v w : Word}

def Reach (T : Tab Q) (i j : Q) : Prop := ∃ w, Path T w i j

@[refl] theorem Reach.refl (i : Q) : Reach T i i := ⟨[],rfl⟩

theorem Reach.trans (a : Reach T i j) (b : Reach T j k) : Reach T i k := by
  obtain ⟨s,h⟩ := a
  obtain ⟨t,g⟩ := b
  exact ⟨_,path_join h g⟩

def SCC (T : Tab Q) (x : Q) : Set Q := {y | Reach T x y ∧ Reach T y x}

def Strong (T : Tab Q) : Prop := ∀ i j, Reach T i j

def Useful (A : ReversalCore.NFA Q) : Set Q :=
  {x | Reach A.table A.start x ∧ ∃ y, A.final y ∧ Reach A.table x y}

def Trimmed (A : ReversalCore.NFA Q) : Prop := ∀ x, x ∈ Useful A

theorem Useful.of_around (h : i ∈ Useful A) (a : Reach A.table i j)
    (b : Reach A.table j i) : j ∈ Useful A := by
  obtain ⟨acc,y,fin,out⟩ := h
  exact ⟨acc.trans a,y,fin,b.trans out⟩

/-- A direct integer comparison avoids any hypothesis about the degree. -/
theorem beats_poly (C d a b : ℕ) :
    ∃ k : ℕ, C * (a + k*b)^d < 2^k := by
  let c := C * (a+b)^d
  let r := 2*d + c + 1
  let m := r+r
  have hr : r < 2^r := Nat.lt_two_pow_self
  have small : c + m*d ≤ r*r := by
    have hc : c ≤ r := by unfold r; omega
    have he : r*r = (2*d+c+1)*r := by rfl
    unfold m
    nlinarith
  have hm : c + m*d < 2^m := by
    apply lt_of_le_of_lt small
    rw [show 2^m = 2^r * 2^r from pow_add 2 r r]
    exact Nat.mul_lt_mul_of_lt_of_lt hr hr
  have h : a + 2^m*b ≤ (a+b)*2^m := by
    rw [Nat.add_mul, Nat.mul_comm b]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by exact Nat.two_pow_pos _)) _
  refine ⟨2^m,?_⟩
  calc
    C * (a + 2^m*b)^d ≤ C * ((a+b)*2^m)^d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = c * 2^(m*d) := by rw [mul_pow,← mul_assoc,← pow_mul]
    _ ≤ 2^c * 2^(m*d) := Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self)
    _ = 2^(c+m*d) := (pow_add _ _ _).symm
    _ < 2^(2^m) := Nat.pow_lt_pow_right (by decide) hm

variable [Fintype Q]

theorem accept_ge (A : ReversalCore.NFA Q) (w : Word) (hy : A.final j) :
    val A.table w A.start j ≤ acceptCount A w := by
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun y => if A.final y then val A.table w A.start y else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  simpa only [if_pos hy,acceptCount] using h

theorem repeat_lower (h : 2 ≤ val T w i i) (n : ℕ) :
    2^n ≤ val T (copies w n) i i := by
  induction n with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [copies_succ,pow_succ']
    exact (Nat.mul_le_mul h ih).trans (val_join _ _ _ _ i _)

theorem exponential (acc : Path A.table u A.start i) (out : Path A.table v i j)
    (fin : A.final j) (two : 2 ≤ val A.table w i i) (n : ℕ) :
    2^n ≤ acceptCount A (u ++ copies w n ++ v) := by
  have a : 1 ≤ val A.table u A.start i := (support _ _ _ _).mpr acc
  have b : 1 ≤ val A.table v i j := (support _ _ _ _).mpr out
  have m : 2^n ≤ val A.table (u ++ copies w n) A.start i := by
    simpa only [one_mul] using
      (Nat.mul_le_mul a (repeat_lower two n)).trans (val_join _ _ _ _ i _)
  apply le_trans _ (accept_ge A _ fin)
  simpa only [mul_one] using (Nat.mul_le_mul m b).trans (val_join _ _ _ _ i _)

theorem Poly.loop (p : Poly A) (hi : i ∈ Useful A) (w : Word) :
    val A.table w i i ≤ 1 := by
  obtain ⟨⟨u,acc⟩,j,fin,v,out⟩ := hi
  obtain ⟨C,d,bound⟩ := p
  by_contra! h
  obtain ⟨n,hn⟩ := beats_poly C d (u.length + v.length + 1) w.length
  have e := (exponential acc out fin h n).trans (bound _)
  rw [List.length_append,List.length_append,len_copies,
    show u.length + n*w.length + v.length + 1 = u.length + v.length + 1 + n*w.length by omega] at e
  exact (not_le_of_gt hn) e

theorem Poly.returning (p : Poly A) (hi : i ∈ Useful A) (back : Reach A.table j i)
    (w : Word) : val A.table w i j ≤ 1 := by
  obtain ⟨r,h⟩ := back
  have pos := (support _ _ _ _).mpr h
  exact (Nat.le_mul_of_pos_right _ pos).trans
    ((val_join A.table w r i j i).trans (p.loop hi _))

end
end WSA
