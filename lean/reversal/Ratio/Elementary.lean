import Arithmetic.Common
import Returns.Uniform

/-! The elementary identity and an exact-length threshold. -/
namespace WordSeparation.Ratio
open ReversalCore WordSeparation.Arithmetic WordSeparation.Returns

theorem lcm_identity (n : ℕ) :
    Identity n (List.replicate (M n) false) (List.replicate (M n) true) where
  diff := by
    have pos := M_pos n
    cases h : M n with
    | zero => omega
    | succ d => simp [List.replicate_succ]
  len := by simp
  law T perm x := by
    have one (b : Bool) : run T (List.replicate (M n) b) x = x := by
      have rep (k) : run T (List.replicate k b) x = iterate (T b) k x := by
        induction k with
        | zero => rfl
        | succ k ih => rw [List.replicate_succ',run_append,ih]; rfl
      obtain ⟨d,pos,le,e⟩ := ReversalCore.period (numbers n) (perm b).1 x
      rw [numbers_size] at le
      rw [rep]
      exact iterate_multiple e (divides_M pos le)
    rw [one,one]

theorem lcm_bound (n : ℕ) : hS n ≤ M n :=
  (hS_spec n).2 _ ⟨_,_,lcm_identity n,List.length_replicate⟩

theorem quadratic (k : ℕ) : k*k+2*k+3 ≤ 4*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.succ_mul,Nat.mul_succ,pow_succ]
    omega

theorem overhead (n : ℕ) (hn : 2 ≤ n) : multiplier n ≤ 2^(1194583*n) := by
  have a := quadratic (lg n)
  have b := lg_close (by omega : 0 < n)
  have c := lg_self n
  apply (Nat.pow_le_pow_left (lg_ge n) (149040*lg n+2263)).trans
  rw [← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_add,Nat.mul_left_comm,Nat.mul_comm (lg n) 2263]
  omega

def scale : ℕ := 1200000

theorem threshold {n : ℕ} (hn : 2 ≤ n) :
    hS n * multiplier n ≤ 2^(scale*n) := by
  apply (Nat.mul_le_mul ((lcm_bound n).trans (M_upper n)) (overhead n hn)).trans
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold scale; omega)

theorem elementary_witness {n L : ℕ} (hn : 2 ≤ n) (h : 2^(scale*n) ≤ L) :
    ∃ u v, Witness n (states n) L u v :=
  finite_transfer hn ((threshold hn).trans h)

theorem coarse_states {n : ℕ} (hn : 2 ≤ n) : states n ≤ 6*lg n+19 := by
  have h := (delimiter_bounds hn).2
  have w := width_high n
  unfold states
  omega

theorem general_ratio {n L D d : ℕ} (hn : 2 ≤ n)
    (room : hS n * multiplier n ≤ L) (h : IsH L D d) :
    n*d < D*states n := by
  obtain ⟨u,v,w⟩ := finite_transfer hn room
  obtain ⟨x,y,_,a,b,_,large,_,small,_⟩ := w.costs
  have t := h.2 x y ⟨u,v,w.left,w.right,w.distinct,a,b⟩
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right large h.1.positive)
    (t.trans (Nat.mul_le_mul_left _ small))

end WordSeparation.Ratio
