import WSA.Moment.Orthogonal

/-! A weighted sample with missing residues. The bound holds with arbitrary real coefficients. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Marginal

open Function Finset

def sign₂ (k : ℕ) : ℤ := if k%2 = 0 then 1 else -1
def sign₃ (k : ℕ) : ℤ := if k%3 = 0 then 1 else if k%3 = 1 then -1 else 0
def sign₅ (k : ℕ) : ℤ := if k%5 = 4 then 0 else if k%5%2 = 0 then 1 else -1
def weight (k : ℕ) : ℕ := (1+sign₂ k * sign₃ k * sign₅ k).toNat

def units (d j : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => units d j n + (if n%d = j then weight n else 0)

def copies (d : ℕ) := ∀ j ∈ List.range d, units d j 30 * d = 30

theorem input :
    ((List.range 30).filter fun i => weight i == 0).length = 8 ∧
    weight 1 = 0 ∧ units 1 0 30 = 30 ∧
    ∀ d ∈ [1,2,3,5,6,10,15], copies d := by
  unfold copies
  decide +kernel

theorem unit_sum (d j n : ℕ) : units d j n =
    ∑ i ∈ range n, if i%d = j then weight i else 0 := by
  induction n with
  | zero => simp [units]
  | succ n ih => rw [units,ih,sum_range_succ]

def total (f : ℕ → ℝ) := ∑ i ∈ range 30, (weight i : ℝ) * f i

theorem mass {j d : ℕ} (a : d ∈ [1,2,3,5,6,10,15]) (h : j < d) :
    total (fun i => if i%d = j then 1 else 0) = 30/(d:ℝ) := by
  have t := input.2.2.2 d a j (List.mem_range.mpr h)
  rw [unit_sum] at t
  apply (eq_div_iff (by exact_mod_cast (show d ≠ 0 by omega))).mpr
  have s := congrArg (fun x : ℕ => (x:ℝ)) t
  simpa only [total,Nat.cast_mul,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,
    Nat.cast_ofNat,mul_ite,mul_one,mul_zero] using s

theorem periodic {d : ℕ} {f : ℕ → ℝ} (a : d ∈ [1,2,3,5,6,10,15]) (h : Periodic f d) :
    total f = 30 * Moment.mean 10 f := by
  have z : 0 < d ∧ d ≤ 10^2 := by simp at a; omega
  let F (i j : ℕ) := f j * (if i%d = j then (1:ℝ) else 0)
  have e : f = fun i => ∑ j ∈ range d, F i j := by
    funext i
    simp [F,Nat.mod_lt i z.1,Moment.reduce h]
  rw [Moment.uniform z.1 z.2 h,sum_div,mul_sum]
  conv_lhs => rw [e]
  unfold total
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j u
  unfold F
  simp_rw [mul_left_comm (↑(weight _)) (f j)]
  rw [← mul_sum,show (∑ i ∈ range 30, (weight i : ℝ) *
    if i%d = j then 1 else 0) = 30/(d:ℝ) from mass a (mem_range.mp u)]
  ring

def frequencies : Finset ℕ := {1,2,3,5}

theorem mixed {p r : ℕ} (a : p ∈ frequencies) (b : r ∈ frequencies)
    {f g : ℕ → ℝ} (u : Periodic f p) (v : Periodic g r) :
    total (fun i => f i*g i) = 30 * Moment.mean 10 (fun i => f i*g i) := by
  by_cases e : p = r
  · subst r
    have d : p ∈ [1,2,3,5,6,10,15] := by simp [frequencies] at a ⊢; omega
    exact periodic d (fun i => by simp only [u i,v i])
  · have d : p*r ∈ [1,2,3,5,6,10,15] := by
      simp only [frequencies,mem_insert,mem_singleton] at a b
      rcases a with rfl|rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl|rfl <;> first | contradiction | decide
    have s : Periodic f (p*r) := by simpa [mul_comm] using u.nat_mul r
    have t : Periodic g (p*r) := by simpa using v.nat_mul p
    exact periodic d (fun i => by simp only [s i,t i])

theorem distributes (s : Finset ℕ) (u : ℕ → ℕ → ℝ) :
    total (fun i => ∑ p ∈ s, u p i) = ∑ p ∈ s, total (u p) := by
  simp only [total,mul_sum]
  exact sum_comm

theorem second {f : ℕ → ℝ} {F : ℕ → ℕ → ℝ} (h : Moment.Spectrum 10 frequencies F f) :
    total (fun i => f i ^ 2) = 30 * Moment.mean 10 (fun i => f i ^ 2) := by
  have e : (fun i => f i ^ 2) =
      fun i => ∑ p ∈ frequencies, ∑ r ∈ frequencies, F p i * F r i := by
    funext i
    rw [sq,h.expand,sum_mul]
    simp only [mul_sum]
  let g (p i : ℕ) := ∑ r ∈ frequencies, F p i * F r i
  rw [e,distributes frequencies g,Moment.sum 10 frequencies g,mul_sum]
  apply sum_congr rfl
  intro p u
  let k (r i : ℕ) := F p i * F r i
  unfold g
  rw [distributes frequencies k,Moment.sum 10 frequencies k,mul_sum]
  exact sum_congr rfl fun r v => mixed u v (h.period p u) (h.period r v)

def wave (x : ℕ → ℝ) (c : ℝ) (n : ℕ) :=
  c + x (n%2) + x (2+n%3) + x (5+n%5)

theorem spectrum (x : ℕ → ℝ) (c : ℝ) :
    ∃ F, Moment.Spectrum 10 frequencies F (wave x c) := by
  let a := fun n => x (n%2)
  let b := fun n => x (2+n%3)
  let d := fun n => x (5+n%5)
  let m := Moment.mean 10
  let F (p i : ℕ) := if p = 1 then c+m a+m b+m d else if p = 2 then a i - m a
    else if p = 3 then b i - m b else d i - m d
  refine ⟨F,by decide,?_,?_,by decide,?_,?_,?_⟩
  · intro p h e
    simp [frequencies] at h
    rcases h with rfl|rfl|rfl|rfl <;> first | contradiction | decide
  · intro p h
    simp [frequencies] at h
    omega
  · intro p h i
    simp [frequencies] at h
    rcases h with rfl|rfl|rfl|rfl <;> simp [F,a,b,d]
  · intro p h e
    simp [frequencies] at h
    rcases h with rfl|rfl|rfl|rfl
    · contradiction
    all_goals simp [F,m,Moment.sub,Moment.const]
  · intro i
    simp [frequencies,F,wave,a,b,d]
    ring

theorem example_bound (x : ℕ → ℝ) (c : ℝ) (k : ℕ) :
    30 * wave x c k ^ 2 ≤ 11 * ∑ i ∈ range 30, (weight i : ℝ) * wave x c i ^ 2 := by
  obtain ⟨F,h⟩ := spectrum x c
  change _ ≤ 11 * total _
  rw [second h]
  have t := h.max_square k
  norm_num at t
  linarith

end Marginal

end
end WSA
