import WSA.Prime.Four
import Mathlib.Tactic.Ring

/-! Signed sums over ordered samples without replacement. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Jordan

namespace Selection

variable {Q : Type} [DecidableEq Q] {W S : Finset Q} {x : Q} {k : ℕ}

def falling (n : ℤ) : ℕ → ℤ
  | 0 => 1
  | j+1 => n * falling (n-1) j

def sample (f : Q → ℤ) (S : Finset Q) : ℕ → ℤ
  | 0 => 1
  | j+1 => ∑ x ∈ S, f x * sample f (S.erase x) j

theorem size_erase (a : x ∈ S) : ((S.erase x).card : ℤ) = S.card - 1 := by
  have b := card_pos.mpr (show S.Nonempty from ⟨_,a⟩)
  rw [card_erase_of_mem a,Nat.cast_sub b,Nat.cast_one]

theorem same {A : Type} {s : Finset A} {f : A → ℤ} {m : ℤ}
    (h : ∀ i ∈ s, f i = m) : ∑ i ∈ s, f i = s.card * m := by
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul]

theorem image_erase (S : Finset Q) (g : Perm Q) (x : Q) :
    (S.erase x).image g = (S.image g).erase (g x) := by
  ext y
  constructor
  · intro l
    obtain ⟨w,a,rfl⟩ := mem_image.mp l
    exact mem_erase.mpr ⟨g.injective.ne (mem_erase.mp a).1,
      mem_image_of_mem g (mem_erase.mp a).2⟩
  · intro l
    obtain ⟨v,a⟩ := mem_erase.mp l
    obtain ⟨w,h,rfl⟩ := mem_image.mp a
    exact mem_image_of_mem g (mem_erase.mpr ⟨fun z => v (congrArg g z),h⟩)

theorem sample_image (f : Q → ℤ) (S : Finset Q) (k : ℕ) (g : Perm Q) :
    sample (fun i => f (g i)) S k = sample f (S.image g) k := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    rw [sample,sample,sum_image (fun _ _ _ _ e => g.injective e)]
    simp_rw [ih,image_erase]

variable [Fintype Q] {G : Subgroup (Perm Q)} {g : Perm Q}

theorem image_all (hw : Supported G W) (i : g ∈ G) : W.image g = W :=
  eq_of_subset_of_card_le (image_subset_iff.mpr fun _ l => hw.mem i l)
    (card_image_of_injective _ g.injective).ge

theorem first_mean (hw : Supported G W) (tr : Trans G W) (a : x ∈ W) (f : Q → ℤ) :
    (W.card : ℤ) * (∑ g : G, f (g.val x)) = Fintype.card G * ∑ i ∈ W, f i := by
  have t (i) (hi : i ∈ W) : (∑ g : G, f (g.val i)) = ∑ g : G, f (g.val x) := by
    obtain ⟨v,u,r⟩ := tr _ a _ hi
    refine Fintype.sum_equiv (Equiv.mulRight (⟨v,u⟩ : G)) _ _ (fun g => ?_)
    change f (g.val i) = f (g.val (v x))
    rw [r]
  rw [← same t,sum_comm,← card_univ]
  refine same fun g _ => ?_
  conv_rhs => rw [← image_all hw g.property]
  rw [sum_image (fun _ _ _ _ h => g.val.injective h)]

theorem averaging (G : Subgroup (Perm Q)) (x : Q) (f : Perm Q → ℤ) :
    (∑ g : G, ∑ h : stop G x, f (g.val*h.val)) =
    Fintype.card (stop G x) * ∑ g : G, f g.val := by
  rw [sum_comm,← card_univ]
  refine same fun h _ => ?_
  exact Fintype.sum_equiv (Equiv.mulRight (⟨h.val,h.property.1⟩ : G)) _ _ (fun _ => rfl)

theorem card_pos_int (G : Subgroup (Perm Q)) : 0 < (Fintype.card G : ℤ) := by
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)

/-- The expected signed sum is given by the two falling factorials.
The polynomial form also works for empty inputs. -/
theorem mean (hw : Supported G W) (h : Multi G W k) (s : S ⊆ W) (f : Q → ℤ) :
    falling W.card k * (∑ g : G, sample (fun i => f (g.val i)) S k) =
    falling S.card k * (Fintype.card G * sample f W k) := by
  induction k generalizing G W S f with
  | zero => simp [falling,sample]
  | succ k ih =>
    let F (z : Q) := f z * sample f (W.erase z) k
    have entry (x) (a : x ∈ S) :
        falling W.card (k+1) *
          (∑ g : G, f (g.val x)*sample (fun i => f (g.val i)) (S.erase x) k) =
        falling (S.card-1) k * (Fintype.card G * sample f W (k+1)) := by
      let R (g : Perm Q) := f (g x) * sample (fun i => f (g i)) (S.erase x) k
      have row (g : G) : falling (W.card-1) k * (∑ j : stop G x, R (g.val*j.val)) =
          falling (S.card-1) k * (Fintype.card (stop G x) * F (g.val x)) := by
        have J := ih (hw.stop x) (h.2 x (s a)) (erase_subset_erase x s)
          (fun i => f (g.val i))
        rw [size_erase a,size_erase (s a),sample_image f _ _ g.val,image_erase,
          image_all hw g.property] at J
        have u (j : stop G x) : R (g.val*j.val) =
            f (g.val x) * sample (fun i => f (g.val (j.val i))) (S.erase x) k := by
          simp only [R,Perm.mul_apply,(stop_mem.mp j.property).2]
        simp_rw [u]
        rw [← mul_sum,mul_left_comm,J]
        unfold F
        ac_rfl
      have A := sum_congr (s₁ := univ) rfl (fun g _ => row g)
      rw [← mul_sum,averaging,← mul_sum,← mul_sum] at A
      have A' : falling (W.card-1) k * (∑ g : G, R g.val) =
          falling (S.card-1) k * ∑ g : G, F (g.val x) := by
        rw [mul_left_comm _ (Fintype.card (stop G x) : ℤ),
          mul_left_comm _ (Fintype.card (stop G x) : ℤ)] at A
        exact mul_left_cancel₀ (ne_of_gt (card_pos_int _)) A
      rw [falling,mul_assoc]
      change (W.card : ℤ) * (falling (W.card-1) k * ∑ g : G, R g.val) = _
      rw [A',mul_left_comm,first_mean hw h.tr (s a) F]
      rfl
    conv_lhs =>
      arg 2
      arg 2
      ext g
      rw [sample]
    rw [sum_comm,mul_sum,same entry,← mul_assoc]
    rfl

end Selection

end Jordan

end
end WSA
