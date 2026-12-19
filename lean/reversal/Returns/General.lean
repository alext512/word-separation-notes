import Arithmetic.Log

/-! The auxiliary return lemma with arbitrary fixed polynomial exponent.
Words and state types may lie in different universes. -/
namespace WordSeparation.Returns
open Finset ReversalCore Real
universe u v

noncomputable section

def exponent (a n : ℕ) := (a+2)*(460*((a+2)*lg n)+124)+a
def constant (a : ℕ) : ℝ := ((a:ℝ)+2)*(1840*((a:ℝ)+2)+248)+2*a

variable {a n : ℕ}

theorem capacity (hn : 2 ≤ n) (a : ℕ) :
    (family (n^a)).card + n^((a+1)*2) ≤ (n^(a+2))^2 := by
  have pos : 0 < n := by omega
  have f := family_size (n^a)
  have le : n^a ≤ n^((a+1)*2) := Nat.pow_le_pow_right pos (by omega)
  have h := Nat.pow_pos (n := (a+1)*2) pos
  have d : 4 ≤ n^2 := by simpa using Nat.pow_le_pow_left hn 2
  have m := Nat.mul_le_mul_left (n^((a+1)*2)) d
  rw [← Nat.pow_mul,show (a+2)*2=(a+1)*2+2 by omega,Nat.pow_add]
  omega

theorem dimension (n a : ℕ) :
    Fintype.card (Memory n (n^a) × Memory n (n^a)) = n^((a+1)*2) := by
  simp only [Memory,Fintype.card_prod,Fintype.card_fin]
  rw [← Nat.pow_succ',Nat.pow_mul,pow_two]

theorem numbered_general (hn : 2 ≤ n) (a : ℕ) :
    ∃ ys : List (Fin (n^a)), ys ≠ [] ∧ ys.length ≤ n^exponent a n ∧ CommonReturn n ys := by
  haveI : NeZero n := ⟨by omega⟩
  have d : n^(a+2) ≤ 2^((a+2)*lg n) := by
    rw [Nat.mul_comm,Nat.pow_mul]
    exact Nat.pow_le_pow_left (lg_ge n) _
  have real : ∃ w ∈ family (n^a), w ≠ [] :=
    ⟨_,token_mem (0 : Fin (n^a)),by simp [token]⟩
  obtain ⟨w,nz,b,len,safe⟩ := protected_return (Nat.pow_pos (by omega))
    (dimension n a).le (capacity hn a) (mem_insert_self _ _) real (family_length _) d
  obtain ⟨ys,e,le⟩ := decoded b
  have k : 2 ≤ n^(a+2) := hn.trans (Nat.le_self_pow (by omega) _)
  have q := Nat.mul_le_mul_right (n^a) (DFA.Cost.bound k ((a+2)*lg n))
  rw [← Nat.pow_mul,← Nat.pow_add] at q
  refine ⟨ys,?_,le.trans (len.trans q),via_code ?_⟩
  · intro h
    exact nz (by rw [e,h]; rfl)
  · rwa [← e]

theorem budget_general (hn : 2 ≤ n) (a : ℕ) :
    ((n^exponent a n : ℕ):ℝ) ≤ exp (constant a * (log n)^2) := by
  have pn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Nat.cast_pow,← Real.log_le_iff_le_exp (by positivity),log_pow]
  have l := WordSeparation.Ratio.log_lower hn
  have u := WordSeparation.Ratio.lg_coarse hn
  rw [pow_two,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  unfold exponent constant
  push_cast
  have first := mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ (a:ℝ)+2)
  have line : 460*(((a:ℝ)+2)*lg n)+124 ≤ (1840*((a:ℝ)+2)+248)*log n := by
    linarith
  linarith [mul_le_mul_of_nonneg_left line (by positivity : 0 ≤ (a:ℝ)+2),
    mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) a)]

def read {A : Type u} {E : Type v} (T : A → E → E) (w : List A) (s : E) :=
  w.foldl (fun x b => T b x) s

/-- Bijection of the actual image, with no minimum-rank condition. -/
def Simultaneous {A : Type u} (n : ℕ) (w : List A) :=
  ∀ (E : Type v) [Fintype E], Fintype.card E ≤ n → ∀ (T : A → E → E) (b : A),
    Set.BijOn (read T (b::w)) (Set.range (read T w)) (Set.range (read T w))

theorem embedding {E : Type v} [Fintype E] {n : ℕ} (size : Fintype.card E ≤ n) :
    ∃ f : E → Fin n, Function.Injective f := by
  let f : E → Fin n := fun y => Fin.castLE size (Fintype.equivFin E y)
  exact ⟨f,fun x y h => (Fintype.equivFin E).injective (Fin.ext (congrArg (@Fin.val n) h))⟩

theorem transport {A : Type u} {N : ℕ} {ys : List (Fin N)} (f : Fin N → A)
    (onto : Function.Surjective f) (h : CommonReturn n ys) :
    Simultaneous.{u,v} n (ys.map f) := by
  classical
  intro E inst size T b
  obtain ⟨c,rfl⟩ := onto b
  obtain ⟨g,inj⟩ := embedding size
  let w := ys.map f
  let P := Set.range (read T w)
  let F := read T (f c::w)
  have closed : Set.MapsTo F P P := fun i _ => ⟨T (f c) i,rfl⟩
  have one : Set.InjOn F P := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ e
    haveI : Nonempty E := ⟨x⟩
    let r := Function.invFun g
    have rg : ∀ i, r (g i) = i := Function.leftInverse_invFun inj
    let U : Fin N → Fin n → Fin n := fun i z => g (T (f i) (r z))
    have sim (z : E) (xs : List (Fin N)) :
        run U xs (g z) = g (read T (xs.map f) z) := by
      induction xs generalizing z with
      | nil => rfl
      | cons i xs ih =>
        rw [run_cons,show U i (g z) = g (T (f i) z) by simp [U,rg],ih]
        rfl
    have ex := sim x ys
    have ey := sim y ys
    apply inj
    apply (h U c).inj _ _ ⟨g x,ex⟩ ⟨g y,ey⟩
    rw [sim,sim]
    exact congrArg g e
  let G : P → P := fun i => ⟨F i,closed i.property⟩
  have gi : Function.Injective G := by
    intro x y he
    exact Subtype.ext (one x.property y.property (congrArg Subtype.val he))
  refine ⟨closed,one,?_⟩
  intro y hy
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective gi (⟨y,hy⟩ : P)
  exact ⟨x,x.property,congrArg Subtype.val hx⟩

theorem general_returns (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ (A : Type u) [Fintype A] [Nonempty A],
      Fintype.card A ≤ n^a → ∃ w : List A, w ≠ [] ∧
        (w.length:ℝ) ≤ exp (C*(log n)^2) ∧ Simultaneous.{u,v} n w := by
  refine ⟨constant a,by unfold constant; positivity,?_⟩
  intro n hn A fin ne size
  obtain ⟨ys,nz,len,h⟩ := numbered_general hn a
  obtain ⟨j,inj⟩ := embedding size
  let f : Fin (n^a) → A := Function.invFun j
  have onto : Function.Surjective f := fun x => ⟨j x,Function.leftInverse_invFun inj x⟩
  refine ⟨ys.map f,by simpa using nz,?_,transport f onto h⟩
  rw [List.length_map]
  exact le_trans (by exact_mod_cast len) (budget_general hn a)

end
end WordSeparation.Returns
