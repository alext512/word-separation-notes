import WSA.Laws.Layers
import WSA.Prime.Action

/-! Actions on invariant subsets and factor maps, with a reduction to transitive actions. -/
namespace WSA
open ReversalCore Equiv Finset
open scoped Classical
noncomputable section

namespace Laws

variable {Q R : Type} {T : Bool → Perm Q} {U : Bool → Perm R} {φ : Q → R}

def Carries (T : Bool → Perm Q) (U : Bool → Perm R) (φ : Q → R) : Prop :=
  ∀ a x, φ (T a x) = U a (φ x)

theorem Carries.word (h : Carries T U φ) (w : Word) (x : Q) :
    φ (eval T w x) = eval U w (φ x) := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [eval_cons,eval_cons,Perm.mul_apply,Perm.mul_apply,h,ih]

theorem Carries.act (h : Carries T U φ) (A : Code) : Carries (A.act T) (A.act U) φ :=
  fun i => h.word (A.word i)

theorem Carries.powers (h : Carries T U φ) (a : Bool) (n : ℕ) (x : Q) :
    φ ((T a ^ n) x) = (U a ^ n) (φ x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,h,ih]

theorem Carries.lift (h : Carries T U φ) {g : Perm R} (i : g ∈ reach U) :
    ∃ k ∈ reach T, ∀ x, φ (k x) = g (φ x) := by
  induction i using Subgroup.closure_induction with
  | mem g a =>
    obtain ⟨i,rfl⟩ := a
    exact ⟨_,generator_mem T i,h i⟩
  | one => exact ⟨_,(reach T).one_mem,fun _ => rfl⟩
  | mul g f _ _ ih jh =>
    obtain ⟨k,r,s⟩ := ih
    obtain ⟨l,t,q⟩ := jh
    exact ⟨_,(reach T).mul_mem r t,fun x => by rw [Perm.mul_apply,s,q,Perm.mul_apply]⟩
  | inv g _ ih =>
    obtain ⟨k,r,s⟩ := ih
    refine ⟨_,(reach T).inv_mem r,fun x => ?_⟩
    rw [eq_comm,Perm.inv_eq_iff_eq,← s,Perm.apply_inv_self]

variable {S : Finset Q}

def Closed (T : Bool → Perm Q) (S : Finset Q) := ∀ a x, x ∈ S → T a x ∈ S

def restrict (h : Closed T S) (a : Bool) : Perm S :=
  Equiv.ofBijective (fun x => ⟨T a x.val,h a x.val x.property⟩)
    (Finite.injective_iff_bijective.mp fun _ _ e => Subtype.ext ((T a).injective (congrArg Subtype.val e)))

theorem Closed.map (h : Closed T S) : Carries (restrict h) T Subtype.val := fun _ _ => rfl

theorem Closed.law (h : Closed T S) {A : Code} (v : A.law (restrict h)) (x : Q) (a : x ∈ S) :
    A.act T false x = A.act T true x := by
  have K := h.map.act A
  exact ((K false ⟨x,a⟩).symm.trans (congrArg (fun g : Perm S => (g ⟨x,a⟩).val) v)).trans
    (K true ⟨x,a⟩)

theorem Closed.power (h : Closed T S) (a : Bool) {d : ℕ} (e : T a ^ d = 1) :
    restrict h a ^ d = 1 := by
  ext x
  exact (h.map.powers a d x).trans (by rw [e]; rfl)

theorem Closed.fix_pow (h : Closed T S) (a : Bool) {d : ℕ} (e : restrict h a ^ d = 1)
    (x : Q) (u : x ∈ S) : (T a ^ d) x = x :=
  (h.map.powers a d ⟨x,u⟩).symm.trans (by rw [e]; rfl)

theorem Closed.smaller (h : Closed T S) {A : Code} {n : ℕ} (univ : A.Universal n)
    (sm : S.card ≤ n) (x : Q) (a : x ∈ S) : A.act T false x = A.act T true x :=
  h.law (univ S (by rwa [Fintype.card_coe]) _) x a

variable [Fintype Q]

def domain (T : Bool → Perm Q) (x : Q) : Finset Q :=
  univ.filter (fun y => ∃ a ∈ reach T, a x = y)

theorem mem_domain {x y : Q} : y ∈ domain T x ↔ ∃ a ∈ reach T, a x = y :=
  ⟨fun h => (mem_filter.mp h).2,fun e => mem_filter.mpr ⟨mem_univ _,e⟩⟩

theorem closed_domain (T : Bool → Perm Q) (x : Q) : Closed T (domain T x) := by
  intro i y a
  obtain ⟨f,s,rfl⟩ := mem_domain.mp a
  exact mem_domain.mpr ⟨_,(reach T).mul_mem (generator_mem _ i) s,rfl⟩

theorem trans_domain (T : Bool → Perm Q) (x : Q) :
    Jordan.Trans (reach (restrict (closed_domain T x))) univ := by
  intro y _ z _
  obtain ⟨f,s,v⟩ := mem_domain.mp y.property
  obtain ⟨g,i,t⟩ := mem_domain.mp z.property
  obtain ⟨a,u,e⟩ := (closed_domain T x).map.lift
    ((reach T).mul_mem i ((reach T).inv_mem s))
  refine ⟨a,u,Subtype.ext ((e y).trans ?_)⟩
  rw [← v,Perm.mul_apply,Perm.inv_apply_self,t]

theorem universal_trans {n : ℕ} {A : Code}
    (h : ∀ (Q : Type) [Fintype Q] [DecidableEq Q], Fintype.card Q ≤ n →
      ∀ T : Bool → Perm Q, Jordan.Trans (reach T) univ → A.law T) : A.Universal n := by
  intro Q _ cap T
  ext x
  have t := closed_domain T x
  have u := h (domain T x) (by rw [Fintype.card_coe]; exact (card_le_univ _).trans cap)
    (restrict t) (trans_domain T x)
  exact t.law u x (mem_domain.mpr ⟨1,(reach T).one_mem,rfl⟩)

end Laws

end
end WSA
