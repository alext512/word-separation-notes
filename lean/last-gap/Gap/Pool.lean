import Arithmetic.Clocks
import Finite.Gap

/-! A clock choice under two guarded differences. All sums use lists,
since the weights may give several copies of a modulus. -/
namespace WordSeparation.Gap
noncomputable section
open scoped Classical
open GapCore WordSeparation.Arithmetic.Clocks

variable {α : Type} {x y e n : ℕ}

theorem one_le_sum {a : α} {xs : List α} (m : a ∈ xs) (f : α → ℕ) :
    f a ≤ total xs f := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    rw [total_cons]
    rcases List.mem_cons.mp m with rfl|m
    · exact Nat.le_add_right _ _
    exact (ih m).trans (Nat.le_add_left _ _)

theorem average {xs : List α} {f : α → ℕ} (p : 0 < xs.length) (h : total xs f ≤ xs.length*n) :
    ∃ a ∈ xs, f a ≤ n := by
  by_contra! no
  have t := total_le (xs:=xs) (f:=fun _ => n+1) (g:=f) no
  rw [total_const,Nat.mul_succ] at t
  omega

def keep (p : ℕ → Prop) (xs : List ℕ) : List ℕ := by
  classical
  exact xs.filter (fun i => decide (p i))

@[simp] theorem keep_iff {p : ℕ → Prop} {xs : List ℕ} :
    x ∈ keep p xs ↔ x ∈ xs ∧ p x := by
  classical
  simp [keep]

theorem keep_count (p : ℕ → Prop) (xs : List ℕ) (f : ℕ → ℕ) :
    total (keep p xs) f = total xs (fun x => if p x then f x else 0) := by
  classical
  induction xs with
  | nil => simp [keep]
  | cons a xs ih =>
    unfold keep at *
    by_cases h : p a <;> simp [h,ih]

theorem keep_mono (p : ℕ → Prop) (xs : List ℕ) (f : ℕ → ℕ) :
    total (keep p xs) f ≤ total xs f := by
  rw [keep_count]
  apply total_le
  intro i _
  split <;> omega

theorem bad_sum (x : ℕ) (ps : List ℕ) (k : ℕ) :
    total ps (fun q => if q ∣ x then k else 0) = (bad x ps).length*k := by
  induction ps with
  | nil => simp [bad]
  | cons a ps ih =>
    unfold bad at *
    by_cases h : a ∣ x <;> simp [h,ih,Nat.succ_mul,add_comm,add_mul]

theorem conflict (hx : x ≤ 2^e) (hy : y ≤ 2^e) (neq : x ≠ y) (N k : ℕ) :
    total (pool N) (fun q => if x%q=y%q then k else 0) ≤ e*2*k := by
  let z := x-y+(y-x)
  have size : 0 < z ∧ z ≤ 2^e := by unfold z; omega
  apply le_trans _ (Nat.mul_le_mul_right k (bad_bound size.1 size.2 N))
  rw [← bad_sum]
  apply total_le
  intro i _
  by_cases h : x%i=y%i
  · have u : i ∣ z := Nat.dvd_add (diff_dvd h.symm) (diff_dvd h)
    simp [h,u]
  simp [h]

def ban (x y q : ℕ) := x ≠ y ∧ x%q = y%q
def good (x a b q : ℕ) := ¬ ban x a q ∧ ¬ ban x b q
def candidates (e x a b : ℕ) := keep (good x a b) (pool (2*(8*e)+2))

theorem excluded (hx : x ≤ 2^e) (hy : y ≤ 2^e) (N : ℕ) :
    total (pool N) (fun q => if ban x y q then 1 else 0) ≤ 2*e := by
  by_cases h : x=y
  · simp [ban,h,total_const]
  simpa [ban,h,mul_comm] using conflict hx hy h N 1

theorem left_over {a b : ℕ} (hx : x ≤ 2^e) (ha : a ≤ 2^e) (hb : b ≤ 2^e) :
    4*e ≤ (candidates e x a b).length := by
  let N := 2*(8*e)+2
  have le : total (pool N) (fun _ => 1) ≤ total (pool N) (fun q =>
      (if good x a b q then 1 else 0) +
      ((if ban x a q then 1 else 0) + (if ban x b q then 1 else 0))) := by
    apply total_le
    intro q _
    by_cases h : ban x a q <;> by_cases k : ban x b q <;> simp [good,h,k]
  rw [total_add,total_add,← keep_count (good x a b) _ (fun _ => 1),total_const,total_const,Nat.mul_one,Nat.mul_one] at le
  have f := enough (8*e)
  have g := excluded hx ha N
  have h := excluded hx hb N
  change 4*e ≤ (keep (good x a b) (pool N)).length
  change 8*e ≤ (pool N).length at f
  omega

end
end WordSeparation.Gap
