import WSA.Prime.Selection

/-! Polynomials for the signed second and fourth sample moments. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Jordan

namespace Selection
variable {Q : Type} [DecidableEq Q] {W S : Finset Q} {x : Q} {f : Q → ℤ}

def Signed (f : Q → ℤ) : Prop := ∀ i, f i = 1 ∨ f i = -1

omit [DecidableEq Q] in
theorem Signed.compose (s : Signed f) (g : Perm Q) : Signed (fun i => f (g i)) :=
  fun i => s (g i)

theorem one (f : Q → ℤ) (S : Finset Q) : sample f S 1 = ∑ i ∈ S, f i := by
  simp [sample]

theorem total_erase (f : Q → ℤ) (a : x ∈ S) :
    (∑ i ∈ S.erase x, f i) = (∑ i ∈ S, f i) - f x :=
  eq_sub_of_add_eq (sum_erase_add _ _ a)

theorem Signed.second (s : Signed f) (S : Finset Q) :
    sample f S 2 = (∑ i ∈ S, f i)^2 - S.card := by
  let t := ∑ i ∈ S, f i
  have e (x) (a : x ∈ S) : f x * sample f (S.erase x) 1 = f x * t - 1 := by
    rw [one,total_erase f a]
    change f x * (t - f x) = _
    rcases s x with v|v <;> rw [v] <;> ring
  rw [sample,sum_congr rfl e,sum_sub_distrib,← sum_mul,sum_const,nsmul_eq_mul,mul_one,sq]

theorem Signed.third (s : Signed f) (S : Finset Q) :
    sample f S 3 = (∑ i ∈ S, f i)^3 - (3*(S.card : ℤ)-2)*(∑ i ∈ S, f i) := by
  let t := ∑ i ∈ S, f i
  let n := (S.card : ℤ)
  have e (x) (a : x ∈ S) :
      f x * sample f (S.erase x) 2 = f x * (t^2 - n + 2) - 2*t := by
    rw [s.second,total_erase f a,size_erase a]
    change f x * ((t - f x)^2 - (n-1)) = _
    rcases s x with v|v <;> rw [v] <;> ring
  rw [sample,sum_congr rfl e,sum_sub_distrib,← sum_mul,sum_const,nsmul_eq_mul]
  change t * (t^2 - n + 2) - n*(2*t) = t^3 - (3*n-2)*t
  ring

theorem Signed.fourth (s : Signed f) (S : Finset Q) :
    sample f S 4 = (∑ i ∈ S, f i)^4 - (6*(S.card : ℤ)-8)*(∑ i ∈ S, f i)^2 +
      3*(S.card : ℤ)*(S.card - 2) := by
  let t := ∑ i ∈ S, f i
  let n := (S.card : ℤ)
  have e (x) (a : x ∈ S) :
      f x * sample f (S.erase x) 3 = f x * (t^3 - (3*n-8)*t) - (3*t^2 - 3*(n-2)) := by
    rw [s.third,total_erase f a,size_erase a]
    change f x * ((t - f x)^3 - (3*(n-1)-2)*(t - f x)) = _
    rcases s x with v|v <;> rw [v] <;> ring
  rw [sample,sum_congr rfl e,sum_sub_distrib,← sum_mul,sum_const,nsmul_eq_mul]
  change t * (t^3 - (3*n-8)*t) - n*(3*t^2 - 3*(n-2)) =
    t^4 - (6*n-8)*t^2 + 3*n*(n-2)
  ring

end Selection

end Jordan

end
end WSA
