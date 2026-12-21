import WSA.Public.Core
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Ordinary arithmetic counts runs of a relational table. Its positive support is
exactly the endpoint relation of the public single-start model.
-/

namespace WSA
open ReversalCore
open scoped Classical
noncomputable section

abbrev Rel (Q : Type) := Q → Q → Prop
abbrev Tab := ReversalCore.RelationTable
abbrev Mat (Q : Type) := Matrix Q Q ℕ

variable {Q : Type} {T : Tab Q} {x y z : Q} {u v w : Word}

/-- Composition in reading order. -/
def comp (R S : Rel Q) : Rel Q := fun i k => ∃ j, R i j ∧ S j k

infixr:75 " ⨾ " => WSA.comp

theorem comp_assoc (R S H : Rel Q) : (R ⨾ S) ⨾ H = R ⨾ S ⨾ H := by
  funext i j
  apply propext
  constructor
  · rintro ⟨k,⟨t,a,b⟩,c⟩
    exact ⟨t,a,k,b,c⟩
  · rintro ⟨t,a,k,b,c⟩
    exact ⟨k,⟨t,a,b⟩,c⟩

@[simp] theorem comp_id (R : Rel Q) : R ⨾ Eq = R := by
  funext x y
  simp [comp]

@[simp] theorem id_comp (R : Rel Q) : Eq ⨾ R = R := by
  funext x y
  simp [comp]

theorem comp_mono {R S U V : Rel Q} (h : R ≤ S) (k : U ≤ V) : R ⨾ U ≤ S ⨾ V := by
  rintro i j ⟨a,p,q⟩
  exact ⟨a,h _ _ p,k _ _ q⟩

@[simp] theorem path_nil (T : Tab Q) : Path T [] = Eq := rfl
@[simp] theorem path_bit (T : Tab Q) (b : Bool) : Path T [b] = T b := by
  funext i j
  simp [Path]

theorem path_cons (T : Tab Q) (b : Bool) (w : Word) : Path T (b::w) = T b ⨾ Path T w := rfl

theorem path_append (T : Tab Q) (u v : Word) :
    Path T (u ++ v) = Path T u ⨾ Path T v := by
  induction u with
  | nil => simp
  | cons b u ih => rw [List.cons_append,path_cons,path_cons,ih,comp_assoc]

theorem path_join (p : Path T u x y) (q : Path T v y z) : Path T (u ++ v) x z := by
  rw [path_append]
  exact ⟨y,p,q⟩

def rp (R : Rel Q) : ℕ → Rel Q
  | 0 => Eq
  | n+1 => R ⨾ rp R n

@[simp] theorem rp_zero (R : Rel Q) : rp R 0 = Eq := rfl
theorem rp_succ (R : Rel Q) (n : ℕ) : rp R (n+1) = R ⨾ rp R n := rfl
@[simp] theorem rp_one (R : Rel Q) : rp R 1 = R := by rw [rp_succ,rp_zero,comp_id]

theorem rp_add (R : Rel Q) (n m : ℕ) : rp R (n+m) = rp R n ⨾ rp R m := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add,rp_succ,rp_succ,ih,comp_assoc]

theorem rp_succ' (R : Rel Q) (n : ℕ) : rp R (n+1) = rp R n ⨾ R := by
  rw [rp_add,rp_one]

def copies (w : Word) (n : ℕ) : Word := (List.replicate n w).flatten

@[simp] theorem copies_zero (w : Word) : copies w 0 = [] := rfl
theorem copies_succ (w : Word) (n : ℕ) : copies w (n+1) = w ++ copies w n := by
  simp only [copies,List.replicate_succ,List.flatten_cons]

@[simp] theorem len_copies (w : Word) (n : ℕ) : (copies w n).length = n * w.length := by
  induction n with
  | zero => simp
  | succ n ih => rw [copies_succ,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

@[simp] theorem count_copies (w : Word) (n : ℕ) (b : Bool) :
    (copies w n).count b = n * w.count b := by
  induction n with
  | zero => simp
  | succ n ih => rw [copies_succ,List.count_append,ih,Nat.succ_mul,Nat.add_comm]

theorem path_copies (T : Tab Q) (w : Word) (n : ℕ) :
    Path T (copies w n) = rp (Path T w) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies_succ,path_append,ih,rp_succ]

/-- Every inhabitant records successive state choices and the transition proofs. -/
def Runs (T : Tab Q) : Word → Q → Q → Type
  | [], i, j => PLift (i = j)
  | b::w, i, j => Σ k : Q, PLift (T b i k) × Runs T w k j

def indic (R : Rel Q) : Mat Q := Matrix.of fun i j => if R i j then 1 else 0
@[simp] theorem indic_apply (R : Rel Q) (i j : Q) : indic R i j = if R i j then 1 else 0 := rfl

variable [Fintype Q]

def val (T : Tab Q) : Word → Mat Q
  | [] => 1
  | b :: w => indic (T b) * val T w

@[simp] theorem val_nil (T : Tab Q) : val T [] = 1 := rfl
theorem val_cons (T : Tab Q) (b : Bool) (w : Word) :
    val T (b::w) = indic (T b) * val T w := rfl
@[simp] theorem val_bit (T : Tab Q) (b : Bool) : val T [b] = indic (T b) := by
  rw [val_cons,val_nil,mul_one]

theorem val_append (T : Tab Q) (u v : Word) :
    val T (u ++ v) = val T u * val T v := by
  induction u with
  | nil => simp
  | cons b u ih => rw [List.cons_append,val_cons,val_cons,ih,mul_assoc]

theorem val_copies (T : Tab Q) (w : Word) (n : ℕ) :
    val T (copies w n) = val T w ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [copies_succ,val_append,ih,pow_succ']

def runFintype (T : Tab Q) : ∀ (w : Word) (i j : Q), Fintype (Runs T w i j)
  | [], i, j => by rw [Runs]; infer_instance
  | b::w, i, j => by
    rw [Runs]
    letI : ∀ k, Fintype (Runs T w k j) := fun k => runFintype T w k j
    infer_instance

attribute [instance] runFintype

theorem card_proof (p : Prop) : Fintype.card (PLift p) = if p then 1 else 0 := by
  by_cases h : p
  · letI : Unique (PLift p) := ⟨⟨⟨h⟩⟩,fun _ => Subsingleton.elim _ _⟩
    simp [h]
  · letI : IsEmpty (PLift p) := ⟨fun a => h a.down⟩
    simp [h]

theorem card_runs (T : Tab Q) (w : Word) (i j : Q) :
    Fintype.card (Runs T w i j) = val T w i j := by
  induction w generalizing i with
  | nil =>
    simp only [Runs, val_nil, Matrix.one_apply]
    exact card_proof _
  | cons b w ih =>
    simp only [Runs, Fintype.card_sigma, Fintype.card_prod, card_proof, ih,
      val_cons, Matrix.mul_apply, indic_apply]

theorem term_le_mul (A B : Mat Q) (i k j : Q) :
    A i k * B k j ≤ (A * B) i j := by
  rw [Matrix.mul_apply]
  exact Finset.single_le_sum (f := fun t => A i t * B t j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)

theorem val_join (T : Tab Q) (u v : Word) (i k j : Q) :
    val T u i k * val T v k j ≤ val T (u ++ v) i j := by
  rw [val_append]
  exact term_le_mul _ _ _ _ _

theorem sum_pos {f : Q → ℕ} : 0 < ∑ i, f i ↔ ∃ i, 0 < f i := by
  constructor
  · intro h
    by_contra he
    have z (i : Q) : f i = 0 := Nat.eq_zero_of_not_pos (fun p => he ⟨i,p⟩)
    simp [z] at h
  · rintro ⟨i,h⟩
    exact lt_of_lt_of_le h (Finset.single_le_sum (f := f)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

theorem support (T : Tab Q) (w : Word) (i j : Q) : 0 < val T w i j ↔ Path T w i j := by
  induction w generalizing i with
  | nil => by_cases h : i = j <;> simp [Path,Matrix.one_apply,h]
  | cons b w ih =>
    rw [val_cons,Matrix.mul_apply,sum_pos,Path]
    refine exists_congr fun k => ?_
    by_cases h : T b i k <;> simp [h,ih]

def EU (T : Tab Q) : Prop := ∀ w i j, val T w i j ≤ 1

theorem EU.indicator (h : EU T) (w : Word) : val T w = indic (Path T w) := by
  ext i j
  rw [indic_apply,← support]
  have := h w i j
  split <;> omega

theorem EU.unique (h : EU T) (w : Word) (i j : Q) :
    Subsingleton (Runs T w i j) :=
  Fintype.card_le_one_iff_subsingleton.mp (by rw [card_runs]; exact h w i j)

theorem EU.of_unique (h : ∀ w i j, Subsingleton (Runs T w i j)) : EU T := by
  intro w i j
  rw [← card_runs]
  exact Fintype.card_le_one_iff_subsingleton.mpr (h w i j)

def acceptCount (A : ReversalCore.NFA Q) (w : Word) : ℕ :=
  ∑ y, if A.final y then val A.table w A.start y else 0

def Accepting (A : ReversalCore.NFA Q) (w : Word) :=
  Σ y, PLift (A.final y) × Runs A.table w A.start y

instance (A : ReversalCore.NFA Q) (w : Word) : Fintype (Accepting A w) := by
  unfold Accepting
  infer_instance

theorem card_accepting (A : ReversalCore.NFA Q) (w : Word) :
    Fintype.card (Accepting A w) = acceptCount A w := by
  simp only [Accepting,Fintype.card_sigma,Fintype.card_prod,card_proof,card_runs,acceptCount]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

theorem accept_iff (A : ReversalCore.NFA Q) (w : Word) :
    A.accepts w ↔ 0 < acceptCount A w := by
  rw [acceptCount,sum_pos]
  refine exists_congr fun i => ?_
  by_cases h : A.final i <;> simp [h,support]

/-- A machine-dependent polynomial bound on all inputs. -/
def Poly (A : ReversalCore.NFA Q) : Prop :=
  ∃ C d : ℕ, ∀ w : Word, acceptCount A w ≤ C * (w.length + 1)^d

def PAtMost (n : ℕ) (u v : Word) : Prop :=
  ∃ q ≤ n, ∃ A : ReversalCore.NFA (Fin q), Poly A ∧ A.separates u v

def IsP (u v : Word) (p : ℕ) : Prop :=
  PAtMost p u v ∧ ∀ k, PAtMost k u v → p ≤ k

end
end WSA
