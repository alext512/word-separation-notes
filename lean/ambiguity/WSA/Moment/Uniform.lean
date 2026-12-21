import WSA.Variation.Cycles

/-! Exact finite real expectations for the independent uniforms of frozen V1 §4. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Moment

open Function Rotation
variable {q d i : ℕ} {f g : ℕ → ℝ} {a : ℝ} {s : Finset ℕ}

def draw (q : ℕ) := rolls (q^2)

def mean (q : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ i, f ((draw q).pick i)) / (Fintype.card (draw q).Ix : ℝ)

theorem step_length (h : (draw q).Gets i) : (turn i).length ≤ q^4+1 := by
  simpa only [turn,List.length_append,List.length_replicate,List.length_singleton,
    show (q^2)^2 = q^4 by ring] using Nat.add_le_add_right (rolls_size (q := q^2) h) 1

theorem cast_avg (q : ℕ) (u : ℕ → ℚ) :
    mean q (fun n => (u n : ℝ)) = ((draw q).avg u : ℝ) := by
  simp [mean,Draw.avg]

theorem const (q : ℕ) (c : ℝ) : mean q (fun _ => c) = c := by
  apply (div_eq_iff (by exact_mod_cast (Fintype.card_pos (α := (draw q).Ix)).ne')).mpr
  simp [mul_comm]

theorem mono (q : ℕ) (h : ∀ i : ℕ, f i ≤ g i) : mean q f ≤ mean q g :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => h _) (Nat.cast_nonneg _)

theorem nonneg (q : ℕ) (h : ∀ i : ℕ, 0 ≤ f i) : 0 ≤ mean q f :=
  (const q 0).symm.trans_le (mono q h)

theorem add (q : ℕ) (f g : ℕ → ℝ) :
    mean q (fun n => f n + g n) = mean q f + mean q g := by
  simp only [mean,sum_add_distrib,add_div]

theorem sub (q : ℕ) (f g : ℕ → ℝ) :
    mean q (fun n => f n - g n) = mean q f - mean q g := by
  simp only [mean,sum_sub_distrib,sub_div]

theorem scale (q : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    mean q (fun n => c * f n) = c * mean q f := by
  simp only [mean,← mul_sum,mul_div_assoc]

theorem sum (q : ℕ) (s : Finset ℕ) (F : ℕ → ℕ → ℝ) :
    mean q (fun n => ∑ i ∈ s, F i n) = ∑ i ∈ s, mean q (F i) := by
  unfold mean
  rw [sum_comm, sum_div]

/-- Every residue of every modulus from one to q squared has the same mass. -/
theorem residue (p : 0 < d) (l : d ≤ q^2) (h : i < d) :
    mean q (fun n => if n%d = i then 1 else 0) = 1/(d : ℝ) := by
  let u := fun n : ℕ => if n%d = i then (1:ℚ) else 0
  have t := rolls_avg (f := u) p l (by intro n; simp [u])
  have e : ∑ j ∈ range d, u j = 1 := by
    rw [sum_congr rfl (g := fun j => if j = i then (1:ℚ) else 0)
      (by intro j m; simp only [u,Nat.mod_eq_of_lt (mem_range.mp m)])]
    simp [h]
  rw [e] at t
  simpa [u,apply_ite (fun x : ℚ => (x:ℝ))] using (cast_avg q u).trans (congrArg (fun x : ℚ => (x:ℝ)) t)

theorem reduce (h : Periodic f d) (n : ℕ) : f (n%d) = f n := by
  have t := h.nat_mul (n/d) (n%d)
  simpa only [Nat.cast_id,mul_comm (n/d),Nat.mod_add_div] using t.symm

theorem uniform (p : 0 < d) (l : d ≤ q^2) (h : Periodic f d) :
    mean q f = (∑ j ∈ range d, f j) / (d : ℝ) := by
  let F (i n : ℕ) := f i * (if n%d = i then (1:ℝ) else 0)
  have e : f = fun n => ∑ i ∈ range d, F i n := by
    funext n
    simp [F,Nat.mod_lt n p,reduce h]
  calc
    _ = mean q (fun n => ∑ i ∈ range d, F i n) := congrArg (mean q) e
    _ = _ := by
      rw [sum,sum_div]
      apply sum_congr rfl
      intro i m
      unfold F
      rw [scale,residue p l (mem_range.mp m)]
      ring

theorem residue_max (p : 0 < d) (l : d ≤ q^2) (h : Periodic f d) (i : ℕ) :
    f i ^ 2 / (d : ℝ) ≤ mean q (fun n => f n ^ 2) := by
  rw [uniform p l (by intro x; simp only [h x])]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have a := single_le_sum (f := fun j => f j ^ 2) (fun _ _ => sq_nonneg _)
    (mem_range.mpr (Nat.mod_lt i p))
  simpa only [reduce h i] using a

theorem residues_equiv {p r : ℕ} (a : 0 < p) (b : 0 < r) (c : p.Coprime r) :
    ∃ e : Fin (p*r) ≃ Fin p × Fin r, ∀ n : Fin (p*r),
      (e n).1.val = n.val % p ∧ (e n).2.val = n.val % r := by
  let g (n : Fin (p*r)) : Fin p × Fin r :=
    (⟨_,Nat.mod_lt n.val a⟩,⟨_,Nat.mod_lt n.val b⟩)
  have bij : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by simp⟩
    intro x y h
    have t : x.val % (p*r) = y.val % (p*r) :=
      (Nat.modEq_and_modEq_iff_modEq_mul c).mp ⟨congrArg (fun z : Fin p × Fin r => z.1.val) h,
        congrArg (fun z : Fin p × Fin r => z.2.val) h⟩
    rw [Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] at t
    exact Fin.ext t
  exact ⟨Equiv.ofBijective g bij,fun _ => ⟨rfl,rfl⟩⟩

theorem independent {p r : ℕ} (a : 0 < p) (b : 0 < r) (c : p.Coprime r)
    (l : p*r ≤ q^2) (u : Periodic f p) (v : Periodic g r) :
    mean q (fun n => f n * g n) = mean q f * mean q g := by
  have t : Periodic (fun n => f n * g n) (p*r) := by
    have s : Periodic f (p*r) := by simpa [mul_comm] using u.nat_mul r
    have z : Periodic g (p*r) := by simpa using v.nat_mul p
    intro n
    simp only [s n,z n]
  rw [uniform (Nat.mul_pos a b) l t,uniform a ((Nat.le_mul_of_pos_right _ b).trans l) u,
    uniform b ((Nat.le_mul_of_pos_left _ a).trans l) v,Nat.cast_mul,div_mul_div_comm]
  congr 1
  obtain ⟨e,h⟩ := residues_equiv a b c
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  refine Eq.trans (Fintype.sum_equiv e _ (fun m => f m.1.val * g m.2.val) ?_) ?_
  · intro i
    simp only [(h i).1,(h i).2,reduce u,reduce v]
  · rw [Fintype.sum_prod_type,sum_mul]
    simp only [mul_sum]

end Moment

end
end WSA
