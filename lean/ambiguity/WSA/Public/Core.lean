/- Source ranges and CC0 attribution are in INPUTS.md. -/
import Std
import Mathlib.Logic.Function.Basic

/-! Finite core brought forward to Lean 4.19.0 from ReversalCore. -/

/-! ## ReversalCore.Finite -/

/-! Small finite-set utilities. Covers need not be duplicate-free. Their
lengths bound the numbers of elements, which is all the proofs require. -/

namespace ReversalCore

variable {A B : Type} {n i j m : Nat}

structure Cover (A : Type) where
  elems : List A
  full : ∀ x, x ∈ elems

def Cover.size (C : Cover A) := C.elems.length

def numbers (n : Nat) : Cover (Fin n) where
  elems := List.finRange n
  full a := by
    refine List.mem_iff_getElem.mpr ⟨a.val,by simp,?_⟩
    apply Fin.ext
    rw [List.getElem_finRange]
    rfl

@[simp] theorem numbers_size (n : Nat) : (numbers n).size = n :=
  List.length_finRange

def bits : Cover Bool := ⟨[false,true],by intro x; cases x <;> simp⟩

def Cover.mapOnto (C : Cover A) (f : A → B) (onto : Function.Surjective f) : Cover B where
  elems := C.elems.map f
  full b := by
    obtain ⟨a,rfl⟩ := onto b
    exact List.mem_map.mpr ⟨a,C.full a,rfl⟩

@[simp] theorem Cover.mapOnto_size (C : Cover A) (f : A → B) (h : Function.Surjective f) :
    (C.mapOnto f h).size = C.size := List.length_map _

def combine {D : Type} (f : A → B → D) (xs : List A) (ys : List B) :=
  xs.flatMap (fun x => ys.map (f x))

theorem mem_combine {D : Type} {xs : List A} {ys : List B} {x : A} {y : B}
    (f : A → B → D) (hx : x ∈ xs) (hy : y ∈ ys) : f x y ∈ combine f xs ys :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

@[simp] theorem combine_length {D : Type} (f : A → B → D) (xs : List A) (ys : List B) :
    (combine f xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [combine]
  | cons x xs ih =>
    unfold combine at *
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]
    omega

def Cover.product (C : Cover A) (D : Cover B) : Cover (A × B) where
  elems := combine Prod.mk C.elems D.elems
  full t := mem_combine Prod.mk (C.full t.1) (D.full t.2)

@[simp] theorem Cover.product_size (C : Cover A) (D : Cover B) :
    (C.product D).size = C.size * D.size := combine_length _ _ _

/-- Among the first n+1 positions two receive the same color. -/
theorem collision (xs : List A) (len : xs.length ≤ n) (f : Nat → A)
    (mem : ∀ i ≤ n, f i ∈ xs) : ∃ i j, i < j ∧ j ≤ n ∧ f i = f j := by
  induction n generalizing xs with
  | zero =>
    have := mem 0 (by omega)
    rw [List.length_eq_zero_iff.mp (by omega : xs.length = 0)] at this
    contradiction
  | succ n ih =>
    by_cases hit : ∃ i < n+1, f i = f (n+1)
    · obtain ⟨i,hi,e⟩ := hit
      exact ⟨i,n+1,hi,Nat.le_refl _,e⟩
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp (mem (n+1) (by omega))
    rw [List.length_append,List.length_cons] at len
    have remain (i) (hi : i ≤ n) : f i ∈ l ++ r := by
      rcases List.mem_append.mp (mem i (by omega)) with h | h
      · exact List.mem_append.mpr (.inl h)
      rcases List.mem_cons.mp h with e | h
      · exact False.elim (hit ⟨i,by omega,e⟩)
      exact List.mem_append.mpr (.inr h)
    obtain ⟨i,j,lt,le,e⟩ := ih (l++r) (by rw [List.length_append]; omega) remain
    exact ⟨i,j,lt,by omega,e⟩

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * factorial n

theorem factorial_pos (n : Nat) : 0 < factorial n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem factorial_ge (n : Nat) : n ≤ factorial n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [factorial]
    exact Nat.le_mul_of_pos_right _ (factorial_pos n)

theorem factorial_div (pos : 0 < i) (le : i ≤ n) : i ∣ factorial n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [factorial]
    by_cases e : i = n+1
    · exact ⟨factorial n,by rw [e]⟩
    obtain ⟨d,hd⟩ := ih (by omega)
    exact ⟨(n+1)*d,by rw [hd,Nat.mul_left_comm]⟩

def iterate (f : A → A) : Nat → A → A
  | 0, x => x
  | n+1, x => f (iterate f n x)

theorem iterate_add (f : A → A) (i j : Nat) (x : A) :
    iterate f (i+j) x = iterate f i (iterate f j x) := by
  induction i with
  | zero => simp [iterate]
  | succ i ih => rw [Nat.succ_add,iterate,ih,iterate]

theorem iterate_multiple {f : A → A} {x : A} (h : iterate f i x = x) (dv : i ∣ m) :
    iterate f m x = x := by
  obtain ⟨n,rfl⟩ := dv
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,iterate_add,h,ih]

theorem period {f : A → A} (C : Cover A) (inj : Function.Injective f) (x : A) :
    ∃ d, 0 < d ∧ d ≤ C.size ∧ iterate f d x = x := by
  have cancel (i) : Function.Injective (iterate f i) := by
    induction i with
    | zero => exact fun _ _ e => e
    | succ i ih => exact fun _ _ e => ih (inj e)
  obtain ⟨i,j,lt,le,e⟩ := collision C.elems (Nat.le_refl C.size)
    (fun l => iterate f l x) (fun _ _ => C.full _)
  refine ⟨j-i,by omega,by omega,cancel i ?_⟩
  rw [← iterate_add,Nat.add_sub_of_le (Nat.le_of_lt lt)]
  exact e.symm

theorem iterate_factorial {f : A → A} (C : Cover A) (inj : Function.Injective f)
    (x : A) : iterate f (factorial C.size) x = x := by
  obtain ⟨d,pos,le,e⟩ := period C inj x
  exact iterate_multiple e (factorial_div pos le)

theorem numbered {Q : Type} {N : Nat} (C : Cover Q) (le : C.size ≤ N) (d : Q) :
    ∃ f : Fin N → Q, Function.Surjective f := by
  refine ⟨fun i => if h : i.val < C.elems.length then C.elems[i.val] else d,?_⟩
  intro x
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (C.full x)
  refine ⟨⟨i,Nat.lt_of_lt_of_le hi le⟩,?_⟩
  simp [hi,e]

end ReversalCore

/-! ## ReversalCore.Actions -/

/-! Complete deterministic transition tables. Input is read left to right. -/

namespace ReversalCore

abbrev Word := List Bool
abbrev Table (Q : Type) := Bool → Q → Q

variable {A Q R : Type} {n : Nat} {u v w : Word}

def run (T : A → Q → Q) : List A → Q → Q
  | [], x => x
  | c::cs, x => run T cs (T c x)

@[simp] theorem run_nil (T : A → Q → Q) (x : Q) : run T [] x = x := rfl
@[simp] theorem run_cons (T : A → Q → Q) (c : A) (cs : List A) (x : Q) :
    run T (c::cs) x = run T cs (T c x) := rfl

theorem run_append (T : A → Q → Q) (s t : List A) (x : Q) :
    run T (s ++ t) x = run T t (run T s x) := by
  induction s generalizing x with
  | nil => rfl
  | cons c cs ih => exact ih (T c x)

theorem run_expand (T : Table Q) (B : A → Word) (s : List A) (x : Q) :
    run T (s.flatMap B) x = run (fun c => run T (B c)) s x := by
  induction s generalizing x with
  | nil => rfl
  | cons c cs ih => rw [List.flatMap_cons,run_append,ih,run_cons]

theorem run_map {B : Type} (T : A → Q → Q) (f : B → A) (s : List B) (x : Q) :
    run T (s.map f) x = run (fun c => T (f c)) s x := by
  induction s generalizing x with
  | nil => rfl
  | cons b bs ih => exact ih (T (f b) x)

theorem run_hom (S : Table Q) (T : Table R) (f : Q → R)
    (step : ∀ b x, f (S b x) = T b (f x)) (w : Word) (x : Q) :
    f (run S w x) = run T w (f x) := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih => rw [run_cons,run_cons,ih,step]

def EqualAction (Q : Type) (u v : Word) :=
  ∀ (T : Table Q) x, run T u x = run T v x

theorem EqualAction.pad (h : EqualAction Q u v) (w : Word) :
    EqualAction Q (u ++ w) (v ++ w) := by
  intro T x
  rw [run_append,run_append,h T x]

/-- Every smaller table lifts along a surjection. A representative
for each target state suffices for all the transitions into that state. -/
theorem EqualAction.down (h : EqualAction (Fin n) u v) (C : Cover Q) (le : C.size ≤ n) :
    EqualAction Q u v := by
  intro T x
  obtain ⟨f,onto⟩ := numbered C le x
  let S : Table (Fin n) := fun b i => Classical.choose (onto (T b (f i)))
  have step (b i) : f (S b i) = T b (f i) := Classical.choose_spec (onto _)
  obtain ⟨i,rfl⟩ := onto x
  rw [← run_hom S T f step,← run_hom S T f step,h S i]

variable {k : Nat}

def binary : Nat → List Word
  | 0 => [[]]
  | k+1 => (binary k).map (List.cons false) ++ (binary k).map (List.cons true)

@[simp] theorem binary_length (k : Nat) : (binary k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [binary,List.length_append,List.length_map,List.length_map,ih,Nat.pow_succ]
    omega

theorem mem_binary : w ∈ binary k ↔ w.length = k := by
  induction k generalizing w with
  | zero => simp [binary]
  | succ k ih =>
    rw [binary,List.mem_append]
    constructor
    · rintro (h|h) <;> obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h <;> rw [List.length_cons,ih.mp ha]
    · cases w with
      | nil => simp
      | cons c w =>
        intro h
        have mem := ih.mpr (by simpa using h : w.length = k)
        cases c
        · exact .inl (List.mem_map.mpr ⟨w,mem,rfl⟩)
        · exact .inr (List.mem_map.mpr ⟨w,mem,rfl⟩)

end ReversalCore

/-! ## ReversalCore.FiniteChoice -/

/-! Subsets as predicates, finite selection and least integers. -/

namespace ReversalCore

variable {A B : Type}

def selections : List A → List (List A)
  | [] => [[]]
  | x :: t => selections t ++ (selections t).map (List.cons x)

theorem selections_length (l : List A) : (selections l).length = 2^l.length := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    rw [selections,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ]
    omega

theorem filter_mem (f : A → Bool) (l : List A) : l.filter f ∈ selections l := by
  induction l with
  | nil => simp [selections]
  | cons x t ih =>
    rw [selections,List.filter_cons]
    split
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))
    · exact List.mem_append.mpr (.inl ih)

def Cover.predicates (C : Cover A) : Cover (A → Prop) where
  elems := (selections C.elems).map fun l x => x ∈ l
  full P := by
    classical
    refine List.mem_map.mpr ⟨_,filter_mem (fun x => decide (P x)) C.elems,?_⟩
    funext x
    simp [C.full]

@[simp] theorem Cover.predicates_size (C : Cover A) : C.predicates.size = 2^C.size := by
  simp only [Cover.size,Cover.predicates,List.length_map,selections_length]

theorem least_nat {P : Nat → Prop} (someP : ∃ t, P t) :
    ∃ t, P t ∧ ∀ j, P j → t ≤ j := by
  obtain ⟨t,pt⟩ := someP
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : ∃ j < t, P j
    · obtain ⟨j,hj,pj⟩ := h
      exact ih j hj pj
    exact ⟨t,pt,fun j pj => Nat.le_of_not_gt (fun lt => h ⟨j,lt,pj⟩)⟩

theorem minimize {P : B → Prop} (start : ∃ b, P b) (cost : B → Nat) :
    ∃ b, P b ∧ ∀ c, P c → cost b ≤ cost c := by
  have realized : ∃ n, ∃ b, P b ∧ cost b = n := by
    obtain ⟨b,hb⟩ := start
    exact ⟨_,b,hb,rfl⟩
  obtain ⟨n,⟨b,hb,rfl⟩,le⟩ := least_nat realized
  exact ⟨b,hb,fun c hc => le _ ⟨c,hc,rfl⟩⟩


end ReversalCore

/-! ## ReversalCore.Models -/

/-! Ordered separation. An NFA has one start, no empty steps,
arbitrary final states, and a relation for each bit. -/

namespace ReversalCore

variable {Q : Type} {n m : Nat} {u v w : Word}

structure DFA (Q : Type) where
  start : Q
  final : Q → Prop
  table : Table Q

def DFA.accepts (A : DFA Q) (w : Word) := A.final (run A.table w A.start)

def DFA.separates (A : DFA Q) (u v : Word) := A.accepts u ∧ ¬ A.accepts v

def DAtMost (n : Nat) (u v : Word) : Prop :=
  ∃ q ≤ n, ∃ A : DFA (Fin q), A.separates u v

theorem EqualAction.excludes (h : EqualAction (Fin n) u v) : ¬ DAtMost n u v := by
  rintro ⟨q,le,A,hu,hv⟩
  apply hv
  unfold DFA.accepts
  rw [← h.down (numbers q) (by simpa) A.table A.start]
  exact hu

theorem DAtMost.symm (h : DAtMost n u v) : DAtMost n v u := by
  obtain ⟨q,le,A,hu,hv⟩ := h
  exact ⟨q,le,⟨A.start,fun x => ¬ A.final x,A.table⟩,hv,fun neg => neg hu⟩

theorem DFA.atMost (A : DFA Q) (C : Cover Q) (le : C.size ≤ n) (sep : A.separates u v) :
    DAtMost n u v := by
  obtain ⟨f,onto⟩ := numbered C le A.start
  obtain ⟨i,e⟩ := onto A.start
  let S : Table (Fin n) := fun b j => Classical.choose (onto (A.table b (f j)))
  have step (b j) : f (S b j) = A.table b (f j) := Classical.choose_spec (onto _)
  let B : DFA (Fin n) := ⟨i,fun j => A.final (f j),S⟩
  have eq (w : Word) : B.accepts w ↔ A.accepts w := by
    change A.final (f (run S w i)) ↔ A.final (run A.table w A.start)
    rw [run_hom _ _ _ step,e]
  exact ⟨n,Nat.le_refl _,B,(eq u).mpr sep.1,fun accepted => sep.2 ((eq v).mp accepted)⟩

theorem distinguish (C : Cover Q) (le : C.size ≤ n) (T : Table Q) (x : Q)
    (diff : run T u x ≠ run T v x) : DAtMost n u v :=
  DFA.atMost ⟨x,fun y => run T u x = y,T⟩ C le ⟨rfl,diff⟩

abbrev RelationTable (Q : Type) := Bool → Q → Q → Prop

def Path (T : RelationTable Q) : Word → Q → Q → Prop
  | [], x, y => x = y
  | b :: w, x, y => ∃ z, T b x z ∧ Path T w z y

structure NFA (Q : Type) where
  start : Q
  final : Q → Prop
  table : RelationTable Q

def NFA.accepts (A : NFA Q) (w : Word) := ∃ y, A.final y ∧ Path A.table w A.start y

def NFA.separates (A : NFA Q) (u v : Word) := A.accepts u ∧ ¬ A.accepts v

def NAtMost (n : Nat) (u v : Word) : Prop :=
  ∃ q ≤ n, ∃ A : NFA (Fin q), A.separates u v

def backwards (T : Table Q) : RelationTable Q := fun b x y => T b y = x

theorem backwards_path (T : Table Q) (w : Word) (x y : Q) :
    Path (backwards T) w x y ↔ run T w.reverse y = x := by
  induction w generalizing x with
  | nil => exact eq_comm
  | cons b w ih =>
    rw [Path,List.reverse_cons,run_append,run_cons,run_nil]
    constructor
    · rintro ⟨z,edge,tail⟩
      rw [(ih _).mp tail]
      exact edge
    · intro h
      exact ⟨_,h,(ih _).mpr rfl⟩

/-- Use the endpoint of the desired input as the unique new start. -/
theorem DAtMost.backward (h : DAtMost n u.reverse v.reverse) : NAtMost n u v := by
  obtain ⟨q,le,A,hu,hv⟩ := h
  let x := run A.table u.reverse A.start
  refine ⟨q,le,⟨x,fun y => y = A.start,backwards A.table⟩,
    ⟨A.start,rfl,(backwards_path _ _ _ _).mpr rfl⟩,?_⟩
  rintro ⟨y,hy,path⟩
  change y = A.start at hy
  subst y
  apply hv
  unfold DFA.accepts
  rw [(backwards_path _ _ _ _).mp path]
  exact hu

def subsets (T : RelationTable Q) : Table (Q → Prop) :=
  fun b S y => ∃ x, S x ∧ T b x y

theorem subsets_path (T : RelationTable Q) (S : Q → Prop) (w : Word) (y : Q) :
    run (subsets T) w S y ↔ ∃ x, S x ∧ Path T w x y := by
  induction w generalizing S with
  | nil => simp [Path]
  | cons b w ih =>
    rw [run_cons,ih]
    constructor
    · rintro ⟨z,⟨x,hx,edge⟩,tail⟩
      exact ⟨x,hx,z,edge,tail⟩
    · rintro ⟨x,hx,z,edge,tail⟩
      exact ⟨z,⟨x,hx,edge⟩,tail⟩

theorem NAtMost.determinize (h : NAtMost n u v) : DAtMost (2^n) u v := by
  obtain ⟨q,le,A,hu,hv⟩ := h
  let B : DFA (Fin q → Prop) :=
    ⟨fun x => A.start = x,fun S => ∃ y, A.final y ∧ S y,subsets A.table⟩
  have eq (w : Word) : B.accepts w ↔ A.accepts w := by
    change (∃ y, A.final y ∧ run (subsets A.table) w (fun x => A.start = x) y) ↔ _
    simp [subsets_path,NFA.accepts]
  refine B.atMost (numbers q).predicates ?_ ⟨(eq u).mpr hu,fun x => hv ((eq v).mp x)⟩
  rw [Cover.predicates_size,numbers_size]
  exact Nat.pow_le_pow_right (by decide) le

theorem NAtMost.lower (h : NAtMost m u v) (hard : ¬ DAtMost n u v) : n < 2^m := by
  obtain ⟨q,le,A,sep⟩ := h.determinize
  exact Nat.lt_of_not_ge (fun ge => hard ⟨q,Nat.le_trans le ge,A,sep⟩)

end ReversalCore

namespace ReversalCore

variable {A : Type} {n L q k t : Nat} {u v z a b : Word} {F : List Word}

theorem flat_length (B : A → Word) (s : List A) {r : Nat} (h : ∀ i, (B i).length = r) :
    (s.flatMap B).length = s.length * r := by
  induction s with
  | nil => simp
  | cons c s ih =>
    rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem flat_count (B : A → Word) (s : List A) (c : Bool) {r : Nat}
    (h : ∀ i, (B i).count c = r) : (s.flatMap B).count c = s.length * r := by
  induction s with
  | nil => simp
  | cons d s ih =>
    rw [List.flatMap_cons,List.count_append,h,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

end ReversalCore

namespace ReversalCore

variable {u v w : Word} {n L q D d : Nat}

def IsD (u v : Word) (D : Nat) := DAtMost D u v ∧ ∀ j, DAtMost j u v → D ≤ j
def IsN (u v : Word) (d : Nat) := NAtMost d u v ∧ ∀ j, NAtMost j u v → d ≤ j

theorem IsD.attained (h : IsD u v D) : ∃ A : DFA (Fin D), A.separates u v := by
  obtain ⟨r,le,A,sep⟩ := h.1
  have eq := Nat.le_antisymm le (h.2 r ⟨r,Nat.le_refl _,A,sep⟩)
  subst r
  exact ⟨A,sep⟩

theorem IsN.attained (h : IsN u v d) : ∃ A : NFA (Fin d), A.separates u v := by
  obtain ⟨r,le,A,sep⟩ := h.1
  have eq := Nat.le_antisymm le (h.2 r ⟨r,Nat.le_refl _,A,sep⟩)
  subst r
  exact ⟨A,sep⟩

theorem IsN.positive (h : IsN u v d) : 0 < d := by
  obtain ⟨A,_⟩ := h.attained
  exact Nat.lt_of_le_of_lt (Nat.zero_le A.start.val) A.start.isLt

abbrev Tape (L : Nat) := {w : Word // w.length ≤ L}

def tapeCover (L : Nat) : Cover (Tape L) where
  elems := ((List.range (L+1)).flatMap binary).map fun w =>
    if h : w.length ≤ L then ⟨w,h⟩ else ⟨[],by simp⟩
  full w := by
    refine List.mem_map.mpr ⟨w.val,?_,by simp [w.property]⟩
    exact List.mem_flatMap.mpr ⟨w.val.length,List.mem_range.mpr (Nat.lt_succ_of_le w.property),
      mem_binary.mpr rfl⟩

def record (L : Nat) : Table (Tape L) := fun b w =>
  if h : w.val.length < L then ⟨b::w.val,by simp; omega⟩ else w

theorem record_run (w : Word) (x : Tape L) (le : w.length+x.val.length ≤ L) :
    (run (record L) w x).val = w.reverse ++ x.val := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih =>
    rw [List.length_cons] at le
    rw [run_cons,ih,List.reverse_cons,List.append_assoc]
    · simp [record,show x.val.length < L by omega]
    · simp [record,show x.val.length < L by omega]; omega

theorem dfa_finite (lu : u.length = L) (lv : v.length = L) (diff : u ≠ v) :
    DAtMost (tapeCover L).size u v := by
  let x : Tape L := ⟨[],by simp⟩
  apply distinguish (tapeCover L) (Nat.le_refl _) (record L) x
  intro eq
  have e := congrArg Subtype.val eq
  rw [record_run u x (by simp [x,lu]),record_run v x (by simp [x,lv])] at e
  exact diff (by simpa [x] using e)

theorem nfa_finite (lu : u.length = L) (lv : v.length = L) (diff : u ≠ v) :
    NAtMost (tapeCover L).size u v :=
  DAtMost.backward (dfa_finite (by simpa) (by simpa) (by simpa))

theorem costs (lu : u.length = L) (lv : v.length = L) (diff : u ≠ v) :
    ∃ D d, IsD u v D ∧ IsN u v d := by
  obtain ⟨D,h⟩ := least_nat (P := fun i => DAtMost i u v) ⟨_,dfa_finite lu lv diff⟩
  obtain ⟨d,g⟩ := least_nat (P := fun i => NAtMost i u v) ⟨_,nfa_finite lu lv diff⟩
  exact ⟨D,d,h,g⟩

end ReversalCore
