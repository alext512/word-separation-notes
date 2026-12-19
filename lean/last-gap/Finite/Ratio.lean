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

def Perm (f : Q → Q) := Function.Injective f ∧ Function.Surjective f

theorem perm_of_inj (C : Cover Q) {f : Q → Q} (inj : Function.Injective f) : Perm f := by
  refine ⟨inj,fun x => ?_⟩
  obtain ⟨d,pos,_,e⟩ := period C inj x
  cases d with
  | zero => omega
  | succ d => exact ⟨iterate f d x,e⟩

/-- An equal-length positive identity on the full permutation group.
The two words themselves must be distinct. -/
structure Identity (n : Nat) (u v : Word) : Prop where
  diff : u ≠ v
  len : u.length = v.length
  law : ∀ T : Table (Fin n), (∀ b, Perm (T b)) → ∀ x, run T u x = run T v x

theorem Identity.cancel {c : Bool} (id : Identity n (u ++ [c]) (v ++ [c])) :
    Identity n u v where
  diff e := id.diff (by rw [e])
  len := by simpa using id.len
  law T perm x := by
    have e := id.law T perm x
    rw [run_append,run_append] at e
    exact (perm c).1 e

private theorem strip_rev (a b : Word) (id : Identity n a.reverse b.reverse) :
    ∃ (s t : Word) (i j : Bool), i ≠ j ∧ Identity n (s ++ [i]) (t ++ [j]) ∧
      s.length + 1 ≤ a.length := by
  induction a generalizing b with
  | nil =>
    have : b = [] := List.length_eq_zero_iff.mp (by simpa using id.len.symm)
    exact False.elim (id.diff (by rw [this]))
  | cons i a ih =>
    cases b with
    | nil => have := id.len; simp at this
    | cons j b =>
      rw [List.reverse_cons,List.reverse_cons] at id
      by_cases e : i = j
      · subst j
        obtain ⟨s,t,i,j,d,h,le⟩ := ih b id.cancel
        exact ⟨s,t,i,j,d,h,Nat.le_succ_of_le le⟩
      exact ⟨_,_,_,_,e,id,by simp⟩

theorem Identity.strip (id : Identity n u v) :
    ∃ (s t : Word) (i j : Bool), i ≠ j ∧ Identity n (s ++ [i]) (t ++ [j]) ∧
      s.length + 1 ≤ u.length := by
  simpa using strip_rev u.reverse v.reverse (n := n) (by simpa using id)

/-- A finite elementary instance. It provides no short-identity estimate. -/
theorem factorial_identity (n : Nat) :
    Identity n (List.replicate (factorial n) false) (List.replicate (factorial n) true) where
  diff := by
    have pos := factorial_pos n
    cases h : factorial n with
    | zero => omega
    | succ d => simp [List.replicate_succ]
  len := by simp
  law T perm x := by
    have rep (b : Bool) (k) : run T (List.replicate k b) x = iterate (T b) k x := by
      induction k with
      | zero => rfl
      | succ k ih => rw [List.replicate_succ',run_append,ih]; rfl
    have e (b) := iterate_factorial (numbers n) (perm b).1 x
    simp only [numbers_size] at e
    rw [rep,rep,e,e]

end ReversalCore

/-! ## ReversalCore.Binary -/

/-! Lexicographic order gives a forward 0-to-1 difference
for every earlier and later word in the list. -/

namespace ReversalCore

variable {a b w : Word} {k t i : Nat}

def Mark (a b : Word) : Prop :=
  ∃ i : Nat, a[i]? = some false ∧ b[i]? = some true

theorem Mark.ne (h : Mark a b) : a ≠ b := by
  rintro rfl
  obtain ⟨i,u,v⟩ := h
  rw [u] at v
  contradiction

theorem Mark.cons (c : Bool) (h : Mark a b) : Mark (c :: a) (c :: b) := by
  obtain ⟨i,p,q⟩ := h
  exact ⟨i+1,p,q⟩

theorem Mark.append (h : Mark a b) (u v : Word) : Mark (a++u) (b++v) := by
  obtain ⟨i,p,q⟩ := h
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp p
  obtain ⟨hj,_⟩ := List.getElem?_eq_some_iff.mp q
  exact ⟨i,by rw [List.getElem?_append_left hi,p],by rw [List.getElem?_append_left hj,q]⟩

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

theorem binary_order (k : Nat) : (binary k).Pairwise Mark := by
  induction k with
  | zero => simp [binary]
  | succ k ih =>
    rw [binary,List.pairwise_append,List.pairwise_map,List.pairwise_map]
    refine ⟨ih.imp (fun h => h.cons false),ih.imp (fun h => h.cons true),?_⟩
    intro x hx y hy
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    exact ⟨0,rfl,rfl⟩

def frame (w : Word) : Word := true :: (w ++ [true])
def candidates (k : Nat) := (binary (k-2)).map frame

theorem candidates_order (k : Nat) : (candidates k).Pairwise Mark := by
  rw [candidates,List.pairwise_map]
  exact (binary_order _).imp (fun h => (h.append [true] [true]).cons true)

def Safe (t : Nat) (w : Word) : Prop :=
  ¬ List.IsInfix (List.replicate t false) w

structure Valid (k t : Nat) (w : Word) : Prop where
  len : w.length = k
  start : w.head? = some true
  finish : w.getLast? = some true
  safe : Safe t w

theorem candidate_len (hk : 2 ≤ k) (hw : w ∈ candidates k) : w.length = k := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  simp only [frame,List.length_append,List.length_cons,List.length_nil,mem_binary.mp hv]
  omega

noncomputable def members (k t : Nat) : List Word := by
  classical
  exact (candidates k).filter (fun w => decide (Safe t w))

theorem mem_members : w ∈ members k t ↔ w ∈ candidates k ∧ Safe t w := by
  classical
  simp [members]

theorem members_order (k t : Nat) : (members k t).Pairwise Mark :=
  (candidates_order k).filter _

theorem members_valid (hk : 2 ≤ k) (hw : w ∈ members k t) : Valid k t w := by
  obtain ⟨cand,safe⟩ := mem_members.mp hw
  refine ⟨candidate_len hk cand,?_,?_,safe⟩
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp cand
    rfl
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp cand
    unfold frame
    rw [← List.cons_append,List.getLast?_concat]

end ReversalCore

/-! ## ReversalCore.Transfer -/

/-! The finite implication. A common return is required only for the
silent letters. Their actions on the ambient set may be singular. -/

namespace ReversalCore

variable {A Q : Type} {n : Nat} {u v z : Word} {F : List Word}

def Image (g : Q → Q) (x : Q) := ∃ y, g y = x

structure PermOn (P : Q → Prop) (g : Q → Q) : Prop where
  closed : ∀ x, P x → P (g x)
  inj : ∀ x y, P x → P y → g x = g y → x = y
  onto : ∀ y, P y → ∃ x, P x ∧ g x = y

/-- Single-letter returns on the actual image, uniformly in the table. -/
def CommonReturn (n : Nat) (W : List A) :=
  ∀ (U : A → Fin n → Fin n) (c : A),
    PermOn (Image (run U W)) (run U (c :: W))

/-- Both starts must use the very same member of F. -/
def Replacement (n : Nat) (z : Word) (F : List Word) :=
  ∀ (T : Table (Fin n)) (x y : Fin n), ∃ f ∈ F,
    run T f x = run T z x ∧ run T f y = run T z y

/-- A list presentation of the silent alphabet. Repetitions are harmless. -/
abbrev Silent (F : List Word) := Bool × Fin F.length

def silent (tag : Bool → Word) (F : List Word) (c : Silent F) : Word :=
  tag c.1 ++ F.get c.2

def expansion (tag : Bool → Word) {F : List Word} (W : List (Silent F)) : Word :=
  W.flatMap (silent tag F)

def chunk (tag : Bool → Word) (z e : Word) (b : Bool) : Word := (tag b ++ z) ++ e
def encode (tag : Bool → Word) (z e a : Word) : Word := e ++ a.flatMap (chunk tag z e)

/-- Extend an injection on an invariant subset by fixing its complement.
The extension is onto by finiteness of the ambient set. -/
theorem extend_perm (C : Cover Q) (P : Q → Prop) (g : Q → Q)
    (closed : ∀ x, P x → P (g x))
    (inj : ∀ x y, P x → P y → g x = g y → x = y) :
    ∃ G : Q → Q, Perm G ∧ ∀ x, P x → G x = g x := by
  classical
  refine ⟨fun x => if P x then g x else x,perm_of_inj C ?_,?_⟩
  · intro x y he
    dsimp only at he
    by_cases px : P x <;> by_cases py : P y
    · exact inj x y px py (by simpa [px,py] using he)
    · rw [if_pos px,if_neg py] at he
      exact False.elim (py (he ▸ closed x px))
    · rw [if_neg px,if_pos py] at he
      exact False.elim (px (he.symm ▸ closed y py))
    · simpa [px,py] using he
  · intro x hx
    exact if_pos hx

theorem CommonReturn.block {W : List (Silent F)} (ret : CommonReturn n W)
    (tag : Bool → Word) (T : Table (Fin n)) (i : Bool) {f : Word} (hf : f ∈ F) :
    PermOn (Image (run T (expansion tag W))) (run T (chunk tag f (expansion tag W) i)) := by
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hf
  let U := fun c => run T (silent tag F c)
  have ex : run T (expansion tag W) = run U W := funext (run_expand T (silent tag F) W)
  have step : run T (chunk tag (F.get j) (expansion tag W) i) = run U ((i,j)::W) := by
    funext x
    rw [chunk,run_append,ex]
    rfl
  rw [ex,step]
  exact ret U (i,j)

/-- The possible collision is tested at the two points *after* reading
the common tag. No single replacement for all states is assumed. -/
theorem visible_extension {W : List (Silent F)} (rep : Replacement n z F)
    (ret : CommonReturn n W) (tag : Bool → Word) (T : Table (Fin n)) (i : Bool) :
    ∃ G : Fin n → Fin n, Perm G ∧ ∀ x, Image (run T (expansion tag W)) x →
      G x = run T (chunk tag z (expansion tag W) i) x := by
  apply extend_perm (numbers n)
  · intro x _
    rw [chunk,run_append]
    exact ⟨_,rfl⟩
  · intro x y px py eq
    obtain ⟨f,hf,ex,ey⟩ := rep T (run T (tag i) x) (run T (tag i) y)
    apply (ret.block tag T i hf).inj x y px py
    simp only [chunk,run_append] at eq ⊢
    rw [ex,ey,eq]

theorem transfer {W : List (Silent F)} (rep : Replacement n z F)
    (ret : CommonReturn n W) (id : Identity n u v) (tag : Bool → Word) :
    EqualAction (Fin n) (encode tag z (expansion tag W) u)
      (encode tag z (expansion tag W) v) := by
  intro T x
  let e := expansion tag W
  let G := fun i => Classical.choose (visible_extension rep ret tag T i)
  have spec (i) := Classical.choose_spec (visible_extension rep ret tag T i)
  have acts (a : Word) (y) (py : Image (run T e) y) :
      run T (a.flatMap (chunk tag z e)) y = run G a y := by
    induction a generalizing y with
    | nil => rfl
    | cons i a ih =>
      rw [List.flatMap_cons,run_append,run_cons,show G i y = _ from (spec i).2 y py]
      apply ih
      rw [chunk,run_append]
      exact ⟨_,rfl⟩
  have px : Image (run T e) (run T e x) := ⟨x,rfl⟩
  rw [encode,encode,run_append,run_append,acts u _ px,acts v _ px]
  exact id.law G (fun i => (spec i).1) _

/-- All starts, all tables and all finite state sets of size at most n.
A common trailing word of arbitrary length can be retained. -/
theorem transfer_all {W : List (Silent F)} (rep : Replacement n z F)
    (ret : CommonReturn n W) (id : Identity n u v) (tag : Bool → Word) (tail : Word)
    (C : Cover Q) (le : C.size ≤ n) :
    EqualAction Q (encode tag z (expansion tag W) u ++ tail)
      (encode tag z (expansion tag W) v ++ tail) :=
  ((transfer rep ret id tag).pad tail).down C le

end ReversalCore

/-! ## ReversalCore.Format -/

/-! The tested position i is zero based. The flag is true for failure. -/

namespace ReversalCore

variable {k t i : Nat} {s z f a b : Word} {d e : Bool} {F : List Word}

def segment (t : Nat) (s : Word) (i : Nat) : Word :=
  (s ++ List.replicate i true) ++ List.replicate t false

@[simp] theorem segment_length (t : Nat) (s : Word) (i : Nat) :
    (segment t s i).length = s.length + i + t := by simp [segment,Nat.add_assoc]

inductive Segments (k t : Nat) : Bool → Word → Prop where
  | nil : Segments k t false []
  | cons {s : Word} {i : Nat} {bit fail : Bool} {w : Word} :
      Valid k t s → s[i]? = some bit → Segments k t fail w →
      Segments k t ((!bit) || fail) (segment t s i ++ w)

theorem Segments.append (x : Segments k t d a) (y : Segments k t e b) :
    Segments k t (d || e) (a ++ b) := by
  induction x with
  | nil => exact y
  | cons valid mark _ ih =>
    rw [List.append_assoc,Bool.or_assoc]
    exact .cons valid mark ih

/-- One tested bit switches from one to zero by changing its data word.
The two outside strings are concatenations of passing segments. -/
def Flip (k t : Nat) (z f : Word) : Prop :=
  ∃ (l r s u : Word) (i : Nat), Segments k t false l ∧ Segments k t false r ∧
    Valid k t s ∧ Valid k t u ∧ s[i]? = some true ∧ u[i]? = some false ∧
    z = l ++ (segment t s i ++ r) ∧ f = l ++ (segment t u i ++ r)

theorem Flip.fails (h : Flip k t z f) : Segments k t true f := by
  obtain ⟨l,r,s,u,i,hl,hr,_,hu,_,bit,_,rfl⟩ := h
  exact hl.append (.cons hu bit hr)

theorem Flip.length (h : Flip k t z f) : f.length = z.length := by
  obtain ⟨l,r,s,u,i,_,_,hs,hu,_,_,rfl,rfl⟩ := h
  simp [hs.len,hu.len]

structure Family (k t : Nat) (z : Word) (F : List Word) : Prop where
  pass : Segments k t false z
  nonempty : F ≠ []
  flips : ∀ f ∈ F, Flip k t z f

def tag (t : Nat) : Bool → Word
  | false => true :: (List.replicate (t+1) false ++ [true,false,true])
  | true => true :: (List.replicate (t+2) false ++ [true,true])

@[simp] theorem tag_length (t : Nat) (i : Bool) : (tag t i).length = t + 5 := by
  cases i <;> simp [tag]

theorem tag_count (t : Nat) (i c : Bool) : (tag t i).count c = (tag t false).count c := by
  cases i <;> cases c <;> simp [tag,List.count_append,List.count_replicate]

end ReversalCore

/-! ## ReversalCore.Reader -/

/-! A total, right-to-left deterministic reader. Countdown state j
means that j further bits must be skipped before testing the next bit. -/

namespace ReversalCore.Reader

inductive State (k t : Nat) where
  | scan (failed : Bool) (zeros : Fin (t+3))
  | count (skip : Fin (k-1))
  | answer (tagBit : Bool)

open State
variable {k t m : Nat} {b : Bool} {u w : Word}

def cover (k t : Nat) : Cover (State k t) where
  elems := combine scan bits.elems (numbers (t+3)).elems ++
           (numbers (k-1)).elems.map count ++ bits.elems.map answer
  full x := by
    cases x with
    | scan f j =>
      exact List.mem_append.mpr (.inl (List.mem_append.mpr
        (.inl (mem_combine scan (bits.full f) ((numbers _).full j)))))
    | count j =>
      exact List.mem_append.mpr (.inl (List.mem_append.mpr
        (.inr (List.mem_map.mpr ⟨j,(numbers _).full j,rfl⟩))))
    | answer b => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨b,bits.full b,rfl⟩))

theorem size (hk : 2 ≤ k) (t : Nat) : (cover k t).size = k + 2*t + 7 := by
  have two : bits.elems.length = 2 := rfl
  have len (i) : (numbers i).elems.length = i := numbers_size i
  simp only [cover,Cover.size,List.length_append,combine_length,two,List.length_map,len]
  omega

def step (k t : Nat) : Table (State k t)
  | _, .answer bit => .answer bit
  | b, .count j =>
    if h : j.val = 0 then .scan (!b) 0 else .count ⟨j.val - 1,by omega⟩
  | false, .scan f j => .scan f ⟨min (j.val+1) (t+2), by omega⟩
  | true, .scan f j =>
    if j.val < t then .scan f 0
    else if j.val = t then
      if f then .scan true 0
      else if h : 2 ≤ k then .count ⟨k-2,by omega⟩ else .scan false 0
    else if f then .scan false 0 else .answer (decide (j.val = t+2))

def start (k t : Nat) : State k t := .scan false 0

@[simp] theorem absorbed (k t : Nat) (w : Word) (b : Bool) :
    run (step k t) w (answer b) = answer b := by
  induction w with
  | nil => rfl
  | cons c w ih => cases c <;> exact ih

theorem ones (k : Nat) (ht : 0 < t) (f : Bool) (i : Nat) :
    run (step k t) (List.replicate i true) (scan f 0) = scan f 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [List.replicate_succ,run_cons]; simpa [step,ht] using ih

theorem zeros (k : Nat) (f : Bool) (hm : m ≤ t+2) :
    run (step k t) (List.replicate m false) (scan f 0) = scan f ⟨m,by omega⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ',run_append,ih (by omega),run_cons,run_nil]
    simp [step,Nat.min_eq_left hm]

theorem countdown (b : Bool) (t : Nat) (w : Word) (i : Fin (k-1))
    (eq : w.length = i.val) :
    run (step k t) (w ++ [b]) (count i) = scan (!b) 0 := by
  induction w generalizing i with
  | nil =>
    have zero := eq.symm
    rw [List.length_nil] at zero
    simp [step,zero]
  | cons c w ih =>
    rw [List.length_cons] at eq
    rw [List.cons_append,run_cons,step,dif_neg (by omega)]
    exact ih _ (by simp [← eq])

theorem tested (hk : 2 ≤ k) (t : Nat) (head : u.head? = some true)
    (len : u.length + 1 = k) (b : Bool) :
    run (step k t) (u ++ [b]) (scan false ⟨t,by omega⟩) = scan (!b) 0 := by
  obtain ⟨v,rfl⟩ := List.head?_eq_some_iff.mp head
  rw [List.length_cons] at len
  rw [List.cons_append,run_cons]
  have first : step k t true (scan false ⟨t,by omega⟩) = count ⟨k-2,by omega⟩ := by
    simp [step,hk]
  rw [first]
  exact countdown _ _ _ _ (by simp; omega)

end ReversalCore.Reader

/-! ## ReversalCore.Scanning -/

/-! A scan through the remainder after a test and through any data
skipped after the first failure returns to counter zero at the next join. -/

namespace ReversalCore

variable {a b w : Word} {k t i : Nat} {c : Bool}

theorem Safe.left (h : Safe t (a++b)) : Safe t a :=
  fun inside => h (inside.trans ⟨[],b,rfl⟩)

theorem Safe.right (h : Safe t (a++b)) : Safe t b :=
  fun inside => h (inside.trans ⟨a,[],by simp⟩)

theorem Safe.rev (h : Safe t w) : Safe t w.reverse := by
  intro inside
  apply h
  simpa using inside.reverse

theorem Safe.ones (ht : 0 < t) (h : Safe t w) (i : Nat) :
    Safe t (List.replicate i true ++ w) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [List.replicate_succ,List.cons_append]
    rintro ⟨l,r,eq⟩
    cases l with
    | nil =>
      cases t with
      | zero => omega
      | succ t => simp [List.replicate_succ] at eq
    | cons b l =>
      simp only [List.cons_append,List.cons.injEq] at eq
      exact ih ⟨l,r,eq.2⟩

theorem at_bit (p : w[i]? = some c) :
    ∃ l r : Word, w = l ++ c :: r ∧ l.length = i := by
  induction w generalizing i with
  | nil => simp at p
  | cons a w ih =>
    cases i with
    | zero =>
      have e : a = c := Option.some.inj p
      exact ⟨[],w,by rw [e]; rfl,rfl⟩
    | succ i =>
      obtain ⟨l,r,h,eq⟩ := ih p
      exact ⟨a :: l,r,congrArg (List.cons a) h,by simp [eq]⟩

namespace Reader
open State

/-- Only zeros from the current run matter for detecting a delimiter. -/
theorem scanning (k : Nat) (ht : 0 < t) (f : Bool) (j : Fin (t+3)) (small : j.val < t)
    (ok : Safe t (List.replicate j.val false ++ w)) :
    ∃ r : Fin (t+3), r.val < t ∧ run (step k t) w (scan f j) = scan f r := by
  induction w generalizing j with
  | nil => exact ⟨j,small,rfl⟩
  | cons c w ih =>
    cases c with
    | true =>
      have tail : Safe t w := by
        intro hit
        apply ok
        exact hit.trans ⟨List.replicate j.val false ++ [true],[],
          by simp only [List.append_nil,List.append_assoc,List.cons_append,List.nil_append]⟩
      have reset : step k t true (scan f j) = scan f 0 := by simp [step,small]
      rw [run_cons,reset]
      exact ih 0 ht tail
    | false =>
      have eq : List.replicate j.val false ++ false :: w =
          List.replicate (j.val+1) false ++ w := by
        rw [List.replicate_succ',List.append_assoc]; rfl
      rw [eq] at ok
      have lt : j.val+1 < t := by
        apply Nat.lt_of_not_ge
        intro ge
        have full : j.val+1 = t := by omega
        rw [full] at ok
        exact ok ⟨[],w,rfl⟩
      have up : step k t false (scan f j) = scan f ⟨j.val+1,by omega⟩ := by
        simp [step,Nat.min_eq_left (show j.val+1 ≤ t+2 by omega)]
      rw [run_cons,up]
      exact ih _ lt ok

theorem scan_end (k : Nat) (ht : 0 < t) (f : Bool) (ok : Safe t w)
    (ends : w = [] ∨ w.getLast? = some true) :
    run (step k t) w (scan f 0) = scan f 0 := by
  rcases ends with rfl | e
  · rfl
  obtain ⟨u,rfl⟩ := List.getLast?_eq_some_iff.mp e
  obtain ⟨r,lt,read⟩ := scanning (w := u) k ht f 0 ht ok.left
  rw [run_append,read]
  simp [step,lt]

theorem skip_failed (k : Nat) (ht : 0 < t) (ok : Safe t w)
    (begins : w.head? = some true) (ends : w.getLast? = some true) :
    run (step k t) w (scan true ⟨t,by omega⟩) = scan true 0 := by
  obtain ⟨u,rfl⟩ := List.head?_eq_some_iff.mp begins
  rw [run_cons,show step k t true (scan true ⟨t,by omega⟩) = scan true 0 by simp [step]]
  apply scan_end k ht true (Safe.right (a := [true]) ok)
  cases u with
  | nil => exact .inl rfl
  | cons c u => exact .inr (by simpa using ends)

theorem segment_read (hk : 2 ≤ k) (ht : 0 < t) (valid : Valid k t w)
    (hit : w[i]? = some c) (f : Bool) :
    run (step k t) (segment t w i).reverse (scan f 0) = scan ((!c) || f) 0 := by
  rw [segment,List.reverse_append,List.reverse_append,List.reverse_replicate,
    List.reverse_replicate,run_append,zeros k f (by omega)]
  have first : (List.replicate i true ++ w.reverse).head? = some true := by
    cases i <;> simp [List.replicate_succ,valid.finish]
  cases f with
  | true =>
    rw [Bool.or_true]
    apply skip_failed k ht (valid.safe.rev.ones ht i) first
    rw [List.getLast?_append,List.getLast?_reverse,valid.start]
    rfl
  | false =>
    rw [Bool.or_false]
    obtain ⟨l,r,rfl,hl⟩ := at_bit hit
    let u := List.replicate i true ++ r.reverse
    have form : List.replicate i true ++ (l ++ c::r).reverse = (u ++ [c]) ++ l.reverse := by
      simp [u,List.reverse_append]
    have len : u.length + 1 = k := by
      have h := valid.len
      simp only [List.length_append,List.length_cons] at h
      simp only [u,List.length_append,List.length_replicate,List.length_reverse]
      omega
    have hu : u.head? = some true := by
      rw [form] at first
      cases h : u with
      | nil => rw [h,List.length_nil] at len; omega
      | cons b v => rw [h] at first; exact first
    rw [form,run_append,tested hk t hu len c]
    apply scan_end k ht _ valid.safe.left.rev
    rw [List.getLast?_reverse]
    cases l with
    | nil => exact .inl rfl
    | cons d l => exact .inr valid.start

theorem payload (hk : 2 ≤ k) (ht : 0 < t) (h : Segments k t c w) :
    run (step k t) w.reverse (start k t) = scan c 0 := by
  induction h with
  | nil => rfl
  | cons v p _ ih =>
    rw [List.reverse_append,run_append,ih,segment_read hk ht v p]

end Reader
end ReversalCore

/-! ## ReversalCore.Blocks -/

/-! Any earlier prefix is harmless once an answer has been reached. -/

namespace ReversalCore.Reader

open State
variable {k t : Nat} {F : List Word} {z : Word}

theorem tag_read (k : Nat) (ht : 2 ≤ t) (f i : Bool) :
    run (step k t) (tag t i).reverse (scan f 0) =
      if f then scan false 0 else answer i := by
  have pos : 0 < t := by omega
  have short : 1 < t := by omega
  have one : step k t true (scan f 0) = scan f 0 := by simp [step,pos]
  cases i with
  | false =>
    have early : run (step k t) [true,false,true].reverse (scan f 0) = scan f 0 := by
      change run (step k t) [true,false,true] (scan f 0) = scan f 0
      rw [run_cons,one]
      simp [step,short]
    rw [tag,List.reverse_cons,List.reverse_append,List.reverse_replicate,
      run_append,run_append,early,zeros k f (by omega)]
    simp [step,show ¬t+1 < t by omega]
  | true =>
    have early : run (step k t) [true,true].reverse (scan f 0) = scan f 0 := by
      change run (step k t) [true,true] (scan f 0) = scan f 0
      rw [run_cons,one,run_cons,one,run_nil]
    rw [tag,List.reverse_cons,List.reverse_append,List.reverse_replicate,
      run_append,run_append,early,zeros k f (by omega)]
    simp [step,show ¬t+2 < t by omega]

theorem silent_read (hk : 2 ≤ k) (ht : 2 ≤ t) (fmt : Family k t z F)
    (W : List (Silent F)) :
    run (step k t) (expansion (tag t) W).reverse (start k t) = start k t := by
  unfold expansion
  induction W with
  | nil => rfl
  | cons c W ih =>
    rw [List.flatMap_cons,List.reverse_append,run_append,ih,silent,
      List.reverse_append,run_append,payload hk (by omega) (fmt.flips _ (F.get_mem c.2)).fails,
      tag_read k ht]
    rfl

/-- A rightmost visible block, followed by any number of silent blocks and
then any number of ones. The earlier prefix may be arbitrary. -/
theorem rightmost (hk : 2 ≤ k) (ht : 2 ≤ t) (fmt : Family k t z F)
    (W : List (Silent F)) (a : Word) (i : Bool) (p : Nat) :
    run (step k t)
      (a ++ chunk (tag t) z (expansion (tag t) W) i ++ List.replicate p true).reverse
      (start k t) = answer i := by
  have pad : run (step k t) (List.replicate p true) (start k t) = start k t :=
    ones k (by omega) false p
  rw [List.reverse_append,List.reverse_replicate,run_append,pad,
    List.reverse_append,run_append,chunk,List.reverse_append,run_append,silent_read hk ht fmt,
    List.reverse_append,run_append,payload hk (by omega) fmt.pass,tag_read k ht]
  exact absorbed _ _ _ _

theorem encoded (hk : 2 ≤ k) (ht : 2 ≤ t) (fmt : Family k t z F)
    (W : List (Silent F)) (a : Word) (i : Bool) (p : Nat) :
    run (step k t)
      (encode (tag t) z (expansion (tag t) W) (a ++ [i]) ++ List.replicate p true).reverse
      (start k t) = answer i := by
  rw [encode,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      ← List.append_assoc]
  exact rightmost hk ht fmt W _ i p

end ReversalCore.Reader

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

/-! ## ReversalCore.Exact -/

/-! Lengths, balance, and the complete finite implication. -/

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

theorem expansion_length (fmt : Family k t z F) (W : List (Silent F)) :
    (expansion (tag t) W).length = W.length * (t + 5 + z.length) := by
  apply flat_length
  intro c
  rw [silent,List.length_append,tag_length,(fmt.flips _ (F.get_mem _)).length]

theorem encoded_length (t : Nat) (z e a : Word) :
    (encode (tag t) z e a).length =
      e.length + a.length * (t + 5 + z.length + e.length) := by
  rw [encode,List.length_append]
  exact congrArg (e.length + ·) (flat_length _ _ (by intro i; simp [chunk,Nat.add_assoc]))

theorem balanced (t : Nat) (z e tail : Word) (same : a.length = b.length) (c : Bool) :
    (encode (tag t) z e a ++ tail).count c = (encode (tag t) z e b ++ tail).count c := by
  have eq (i) : (chunk (tag t) z e i).count c = (chunk (tag t) z e false).count c := by
    simp only [chunk,List.count_append,tag_count t i c]
  simp only [encode,List.count_append,flat_count _ _ c eq,same]

/-- These four properties concern a single ordered pair. -/
structure Bounds (n q : Nat) (u v : Word) : Prop where
  forward : ¬ DAtMost n u v
  backward : DAtMost q u.reverse v.reverse
  small : NAtMost q u v
  lower : ∀ s, NAtMost s u v → n < 2^s

structure Witness (n q L : Nat) (u v : Word) : Prop where
  distinct : u ≠ v
  left : u.length = L
  right : v.length = L
  counts : ∀ c : Bool, u.count c = v.count c
  action : EqualAction (Fin n) u v
  read : DAtMost q u.reverse v.reverse

theorem Witness.swap (h : Witness n q L u v) : Witness n q L v u where
  distinct := Ne.symm h.distinct
  left := h.right
  right := h.left
  counts c := (h.counts c).symm
  action T x := (h.action T x).symm
  read := h.read.symm

theorem Witness.bounds (h : Witness n q L u v) : Bounds n q u v :=
  ⟨h.action.excludes,h.read,h.read.backward,fun _ sep => sep.lower h.action.excludes⟩

theorem Witness.both (h : Witness n q L u v) : Bounds n q u v ∧ Bounds n q v u :=
  ⟨h.bounds,h.swap.bounds⟩

theorem transfer_fixed (hk : 2 ≤ k) (ht : 2 ≤ t) (fmt : Family k t z F)
    (rep : Replacement n z F) {W : List (Silent F)} (ret : CommonReturn n W)
    (id : Identity n a b)
    (room : (expansion (tag t) W).length +
      a.length * ((tag t false ++ z).length + (expansion (tag t) W).length) ≤ L) :
    ∃ u v, Witness n (k + 2*t + 7) L u v := by
  obtain ⟨s,r,i,j,d,h,le⟩ := id.strip
  let e := expansion (tag t) W
  let U := encode (tag t) z e (s ++ [i])
  let V := encode (tag t) z e (r ++ [j])
  have same : U.length = V.length := by
    unfold U V
    rw [encoded_length,encoded_length,h.len]
  have fits : U.length ≤ L := by
    rw [List.length_append,tag_length] at room
    unfold U
    rw [encoded_length,List.length_append,List.length_cons,List.length_nil]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _) room
  let p := L - U.length
  let pad := List.replicate p true
  have len : (U ++ pad).length = L := by
    rw [List.length_append,List.length_replicate]
    exact Nat.add_sub_of_le fits
  have len' : (V ++ pad).length = L := by
    rw [List.length_append,← same,← List.length_append,len]
  have read : DAtMost (k+2*t+7) (U ++ pad).reverse (V ++ pad).reverse := by
    apply distinguish (Reader.cover k t) (Nat.le_of_eq (Reader.size hk t))
      (Reader.step k t) (Reader.start k t)
    unfold U V pad e
    rw [Reader.encoded hk ht fmt W s i p,Reader.encoded hk ht fmt W r j p]
    exact fun eq => d (Reader.State.answer.inj eq)
  have different : U ++ pad ≠ V ++ pad := by
    intro eq
    obtain ⟨_,_,_,hu,hv⟩ := read
    rw [eq] at hu
    exact hv hu
  exact ⟨_,_,different,len,len',balanced t z e pad h.len,
    (transfer rep ret h (tag t)).pad pad,read⟩

/-- The return length is in silent symbols. The block length is in bits. -/
def threshold (h blockLen returnLen : Nat) :=
  returnLen * blockLen + h * (blockLen + returnLen * blockLen)

theorem transfer_threshold (hk : 2 ≤ k) (ht : 2 ≤ t) (fmt : Family k t z F)
    (rep : Replacement n z F) {W : List (Silent F)} (ret : CommonReturn n W)
    (id : Identity n a b) (room : threshold a.length (t + 5 + z.length) W.length ≤ L) :
    ∃ u v, Witness n (k + 2*t + 7) L u v := by
  apply transfer_fixed hk ht fmt rep ret id
  rw [expansion_length fmt,List.length_append,tag_length]
  exact room

end ReversalCore

/-! ## ReversalCore.ManyWords -/

/-! Bound the discarded words by a starting position, and the
length k−t word obtained by deleting a forbidden run. -/

namespace ReversalCore

variable {A : Type} {k t N : Nat} {w : Word}

theorem distinct_bound {xs ys : List A} (nd : xs.Nodup)
    (sub : ∀ a ∈ xs, a ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨avoid,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp (sub x List.mem_cons_self)
    have rest (a) (ha : a ∈ xs) : a ∈ l++r := by
      rcases List.mem_append.mp (sub _ (List.mem_cons_of_mem _ ha)) with h | h
      · exact List.mem_append.mpr (.inl h)
      rcases List.mem_cons.mp h with e | h
      · exact False.elim (avoid (e ▸ ha))
      exact List.mem_append.mpr (.inr h)
    have bound := ih tail rest
    rw [List.length_append] at bound
    rw [List.length_cons,List.length_append,List.length_cons]
    omega

theorem filter_partition (l : List A) (p : A → Bool) :
    (l.filter p).length + (l.filter (fun x => !(p x))).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp only [List.filter_cons,h,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,if_false,if_true,List.length_cons] <;> omega

def insertRun (t i : Nat) (v : Word) : Word :=
  v.take i ++ List.replicate t false ++ v.drop i

def badCover (k t : Nat) : List Word :=
  combine (insertRun t) (List.range k) (binary (k-t))

theorem bad_length (k t : Nat) : (badCover k t).length = k*2^(k-t) := by
  simp only [badCover,combine_length,List.length_range,binary_length]

theorem bad_mem (ht : 0 < t) (len : w.length = k) (bad : ¬ Safe t w) :
    w ∈ badCover k t := by
  obtain ⟨l,r,rfl⟩ := Classical.byContradiction bad
  rw [List.length_append,List.length_append,List.length_replicate] at len
  have pos : l.length ∈ List.range k := List.mem_range.mpr (by omega)
  have tail : l++r ∈ binary (k-t) := mem_binary.mpr (by rw [List.length_append]; omega)
  have h := mem_combine (insertRun t) pos tail
  simpa only [badCover,insertRun,List.take_left,List.drop_left] using h

theorem union_bound (hk : 2 ≤ k) (ht : 0 < t) :
    2^(k-2) ≤ (members k t).length + k*2^(k-t) := by
  classical
  let f (v : Word) := decide (Safe t v)
  let g (v : Word) := !(f v)
  have order := (candidates_order k).filter g
  have distinct : ((candidates k).filter g).Nodup := order.imp (fun h => h.ne)
  have sub (v) (hv : v ∈ (candidates k).filter g) : v ∈ badCover k t := by
    obtain ⟨m,ng⟩ := List.mem_filter.mp hv
    apply bad_mem ht (candidate_len hk m)
    simpa [g,f] using ng
  have bound := distinct_bound distinct sub
  rw [bad_length] at bound
  have total : (members k t).length + ((candidates k).filter g).length = 2^(k-2) := by
    have eq := filter_partition (candidates k) f
    unfold candidates at eq
    rw [List.length_map,binary_length] at eq
    exact eq
  omega

theorem many (hk : 3 ≤ k) (ht : 0 < t) (le : t ≤ k) (room : 8*k ≤ 2^t) :
    2^(k-3) ≤ (members k t).length := by
  have upper := Nat.mul_le_mul_right (2^(k-t)) room
  rw [← Nat.pow_add,Nat.add_sub_of_le le] at upper
  have estimate : 8*(k*2^(k-t)) ≤ 8*2^(k-3) := by
    rw [← Nat.mul_assoc]
    change 8*k*2^(k-t) ≤ 2^3*2^(k-3)
    rw [← Nat.pow_add,Nat.add_sub_of_le hk]
    exact upper
  have bound := union_bound (by omega : 2 ≤ k) ht
  rw [show k-2 = k-3+1 by omega,Nat.pow_succ] at bound
  omega

theorem room_from_six (hk : 6 ≤ k) : 8*k ≤ 2^k := by
  induction hk with
  | refl => decide
  | @step i le ih =>
    rw [Nat.pow_succ]
    have lower : 6 ≤ i := le
    omega

theorem members_upper (k t : Nat) : (members k t).length ≤ 2^k := by
  have le : (members k t).length ≤ (candidates k).length := List.length_filter_le _ _
  rw [candidates,List.length_map,binary_length] at le
  exact Nat.le_trans le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

end ReversalCore

/-! ## ReversalCore.Counting -/

/-! All counts below include multiplicity. Averaging over the rectangular
list of choices does not require independence or a probability space. -/

namespace ReversalCore

variable {A B : Type} {k m : Nat}

noncomputable def keep (xs : List A) (P : A → Prop) : List A := by
  classical
  exact xs.filter fun x => decide (P x)

noncomputable def hits (xs : List A) (P : A → Prop) := (keep xs P).length

@[simp] theorem mem_keep {x : A} {xs : List A} {P : A → Prop} :
    x ∈ keep xs P ↔ x ∈ xs ∧ P x := by
  classical
  simp [keep]

theorem hits_split (xs : List A) (P : A → Prop) :
    hits xs P + hits xs (fun x => ¬ P x) = xs.length := by
  classical
  simpa only [hits,keep,decide_not] using filter_partition xs (fun x => decide (P x))

theorem hits_cons (x : A) (xs : List A) (P : A → Prop) [Decidable (P x)] :
    hits (x::xs) P = (if P x then 1 else 0) + hits xs P := by
  classical
  by_cases h : P x <;> simp [hits,keep,h,Nat.add_comm]

theorem hits_pos {xs : List A} {P : A → Prop} {a : A} (mem : a ∈ xs) (ha : P a) :
    0 < hits xs P :=
  List.length_pos_of_mem (mem_keep.mpr ⟨mem,ha⟩)

theorem some_hit {xs : List A} {P : A → Prop} (h : 0 < hits xs P) :
    ∃ a ∈ xs, P a := by
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos h)
  exact ⟨a,mem_keep.mp ha⟩

def total (xs : List A) (f : A → Nat) := (xs.map f).sum

@[simp] theorem total_cons (x : A) (xs : List A) (f : A → Nat) :
    total (x::xs) f = f x + total xs f := by simp [total]

theorem total_add (xs : List A) (f g : A → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [total_cons,total_cons,total_cons,ih]; omega

theorem hits_total (xs : List A) (P : A → Prop) [DecidablePred P] :
    hits xs P = total xs (fun x => if P x then 1 else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [hits_cons,total_cons,ih]

theorem interchange (xs : List A) (ys : List B) (P : A → B → Prop) :
    total xs (fun x => hits ys (P x)) = total ys (fun y => hits xs (fun x => P x y)) := by
  classical
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [total_cons,show hits [] (fun x => P x y) = 0 from rfl,Nat.zero_add]
      exact ih
  | cons x xs ih =>
    rw [total_cons,ih,hits_total]
    simp only [hits_cons]
    rw [total_add]

theorem total_lower (xs : List A) (f : A → Nat) {m : Nat}
    (h : ∀ x ∈ xs, m ≤ 2*f x) : xs.length*m ≤ 2*total xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have here := h x List.mem_cons_self
    have later := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.length_cons,Nat.succ_mul,total_cons]
    omega

theorem total_upper (xs : List A) (f : A → Nat) (ne : 0 < xs.length) :
    ∃ x ∈ xs, total xs f ≤ xs.length * f x := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : 0 < xs.length
    · obtain ⟨y,hy,le⟩ := ih h
      rw [total_cons,List.length_cons]
      by_cases e : f x ≤ f y
      · exact ⟨y,List.mem_cons_of_mem _ hy,by rw [Nat.succ_mul]; omega⟩
      have mul := Nat.mul_le_mul_left xs.length (Nat.le_of_not_ge e)
      exact ⟨x,List.mem_cons_self,by rw [Nat.succ_mul]; omega⟩
    rw [List.length_eq_zero_iff.mp (by omega : xs.length = 0)]
    exact ⟨x,List.mem_cons_self,by simp [total]⟩

/-- If every request can use at least m/2 choices out of mk, then
a single choice works for at least 1/(2k) of all requests. -/
theorem popular (xs : List A) (ys : List B) (P : A → B → Prop)
    (pm : 0 < m) (pk : 0 < k) (card : ys.length = m*k)
    (good : ∀ x ∈ xs, m ≤ 2*hits ys (P x)) :
    ∃ y ∈ ys, xs.length ≤ (2*k) * hits xs (fun x => P x y) := by
  have lower := total_lower xs (fun x => hits ys (P x)) good
  rw [interchange] at lower
  obtain ⟨y,hy,upper⟩ := total_upper ys (fun y => hits xs (fun x => P x y))
    (card ▸ Nat.mul_pos pm pk)
  refine ⟨y,hy,Nat.le_of_mul_le_mul_left ?_ pm⟩
  rw [Nat.mul_comm m xs.length,Nat.mul_left_comm m (2*k),← Nat.mul_assoc]
  rw [card] at upper
  calc
    _ ≤ _ := lower
    _ ≤ _ := Nat.mul_le_mul_left 2 upper
    _ = _ := by ac_rfl

end ReversalCore

/-! ## ReversalCore.Switch -/

/-! A request consists of a full table and the two *current* states.
All data words are ordered so that a later word can flip a one to a
zero using any earlier member of the same colour. -/

namespace ReversalCore

abbrev Request (n : Nat) := Table (Fin n) × Fin n × Fin n
abbrev Piece := Word × Nat

variable {n k t : Nat} {X : List Word}

def ends (q : Request n) (s : Word) : Fin n × Fin n :=
  (run q.1 s q.2.1, run q.1 s q.2.2)

def advance (q : Request n) (w : Word) : Request n := (q.1,ends q w)

def Passing (X : List Word) (c : Piece) :=
  c.1 ∈ X ∧ c.1[c.2]? = some true

def Switch (X : List Word) (q : Request n) (c : Piece) :=
  Passing X c ∧ ∃ u ∈ X, u[c.2]? = some false ∧ ends q u = ends q c.1

def Good (X : List Word) (k : Nat) (q : Request n) (s : Word) :=
  ∃ i < k, Switch X q (s,i)

def trials (X : List Word) (k : Nat) := combine Prod.mk X (List.range k)

/-- Each colour contains at most one word lacking a switch. -/
theorem few_bad (order : X.Pairwise Mark) (len : ∀ s ∈ X, s.length = k) (q : Request n) :
    hits X (fun s => ¬ Good X k q s) ≤ n*n := by
  let bad := keep X (fun s => ¬ Good X k q s)
  have ord : bad.Pairwise Mark := order.filter _
  have unique : (bad.map (ends q)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ ord
    intro a b ha hb mark eq
    obtain ⟨i,lo,hi⟩ := mark
    have mem := (mem_keep.mp ha).1
    obtain ⟨mem',no⟩ := mem_keep.mp hb
    have lt := (List.getElem?_eq_some_iff.mp hi).choose
    rw [len b mem'] at lt
    exact no ⟨i,lt,⟨mem',hi⟩,a,mem,lo,eq⟩
  let C := (numbers n).product (numbers n)
  have le : (bad.map (ends q)).length ≤ C.size := distinct_bound unique (fun a _ => C.full a)
  rw [List.length_map] at le
  have size : C.size = n*n := by simp [C]
  exact Nat.le_trans le (Nat.le_of_eq size)

theorem trials_good (order : X.Pairwise Mark) (len : ∀ s ∈ X, s.length = k)
    (room : 2*(n*n) ≤ X.length) (q : Request n) :
    X.length ≤ 2*hits (trials X k) (Switch X q) := by
  let good := keep X (Good X k q)
  let passing := keep (trials X k) (Switch X q)
  have sub (s) (h : s ∈ good) : s ∈ passing.map Prod.fst := by
    obtain ⟨mem,i,lt,ok⟩ := mem_keep.mp h
    have e : (s,i) ∈ trials X k := mem_combine Prod.mk mem (List.mem_range.mpr lt)
    exact List.mem_map.mpr ⟨(s,i),mem_keep.mpr ⟨e,ok⟩,rfl⟩
  have unique : good.Nodup := (show good.Pairwise Mark from order.filter _).imp (fun h => h.ne)
  have le := distinct_bound unique sub
  rw [List.length_map] at le
  change hits X (Good X k q) ≤ hits (trials X k) (Switch X q) at le
  have total := hits_split X (Good X k q)
  have bad := few_bad order len q
  omega

/-- All choices are included in the averaging denominator. A positive
number of hits already forces the selected piece to pass. -/
theorem choose_switch (hn : 0 < n) (hk : 0 < k) (order : X.Pairwise Mark)
    (len : ∀ s ∈ X, s.length = k) (room : 2*(n*n) ≤ X.length)
    (qs : List (Request n)) (pos : 0 < qs.length) :
    ∃ c : Piece, Passing X c ∧ qs.length ≤ (2*k) * hits qs (fun q => Switch X q c) := by
  have pm : 0 < X.length := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.mul_pos hn hn)) room
  have card : (trials X k).length = X.length*k := by simp [trials]
  obtain ⟨c,_,many⟩ := popular qs (trials X k) (Switch X) pm hk card
    (fun q _ => trials_good order len room q)
  have h : 0 < hits qs (fun q => Switch X q c) := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,Nat.mul_zero] at many
    omega
  obtain ⟨_,_,p,_⟩ := some_hit h
  exact ⟨c,p,many⟩

end ReversalCore

/-! ## ReversalCore.Greedy -/

/-! The exact failure inequality is kept in integer form. After each
choice only requests still waiting for a switch advance to the next step. -/

namespace ReversalCore

variable {n k t r : Nat} {X : List Word}

def piece (t : Nat) (c : Piece) := segment t c.1 c.2

def render (t : Nat) (cs : List Piece) := cs.flatMap (piece t)

def Serves (X : List Word) (t : Nat) (q : Request n) : List Piece → Prop
  | [] => False
  | c :: cs => Switch X q c ∨ Serves X t (advance q (piece t c)) cs

/-- Enough steps for the number of unserved requests to fall below one.
This is the manuscript's union bound before replacing a power by exp. -/
def Enough (k r requests : Nat) := requests * (2*k-1)^r < (2*k)^r

theorem Enough.step {a b h : Nat} (ok : Enough k (r+1) a)
    (part : h + b = a) (many : a ≤ 2*k*h) : Enough k r b := by
  let d := 2*k
  have count : d * b ≤ a * (d-1) := by
    have eq : d * a = d * h + d * b := by rw [← part,Nat.mul_add]
    change a ≤ d*h at many
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm a d]
    omega
  unfold Enough at ok ⊢
  rw [Nat.pow_succ',Nat.pow_succ',← Nat.mul_assoc] at ok
  have bound : d * (b * (d-1)^r) < d * d^r := by
    rw [← Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ count) ok
  exact Nat.lt_of_mul_lt_mul_left bound

theorem greedy (hn : 0 < n) (hk : 0 < k) (order : X.Pairwise Mark)
    (len : ∀ s ∈ X, s.length = k) (room : 2*(n*n) ≤ X.length)
    (t r : Nat) (qs : List (Request n)) (ok : Enough k r qs.length) :
    ∃ cs : List Piece, cs.length ≤ r ∧ (∀ c ∈ cs, Passing X c) ∧
      ∀ q ∈ qs, Serves X t q cs := by
  induction r generalizing qs with
  | zero =>
    have zero : qs.length = 0 := by simpa [Enough] using ok
    rw [List.length_eq_zero_iff.mp zero]
    exact ⟨[],by simp⟩
  | succ r ih =>
    by_cases ne : 0 < qs.length
    · obtain ⟨c,pass,many⟩ := choose_switch hn hk order len room qs ne
      let missed := keep qs (fun q => ¬ Switch X q c)
      let next := missed.map (fun q => advance q (piece t c))
      have part : hits qs (fun q => Switch X q c) + next.length = qs.length := by
        unfold next
        rw [List.length_map]
        exact hits_split qs (fun q => Switch X q c)
      obtain ⟨cs,le,good,served⟩ := ih next (ok.step part many)
      refine ⟨c::cs,Nat.succ_le_succ le,?_,?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | m
        · exact pass
        exact good a m
      · intro q hq
        by_cases hit : Switch X q c
        · exact .inl hit
        exact .inr (served _ (List.mem_map.mpr ⟨q,mem_keep.mpr ⟨hq,hit⟩,rfl⟩))
    rw [List.length_eq_zero_iff.mp (by omega : qs.length = 0)]
    exact ⟨[],by simp⟩

/-- An elementary integral Bernoulli inequality, with no division. -/
theorem bernoulli (b j : Nat) : (b+j) * b^j ≤ b * (b+1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc]
    apply Nat.le_trans _ (Nat.mul_le_mul_right (b+1) ih)
    rw [Nat.mul_right_comm (b+j.succ),Nat.mul_right_comm (b+j)]
    apply Nat.mul_le_mul_right
    rw [Nat.add_succ,Nat.succ_mul,Nat.mul_succ]
    omega

theorem halve (hk : 0 < k) : 2*(2*k-1)^(2*k) ≤ (2*k)^(2*k) := by
  let b := 2*k-1
  have pos : 0 < b := by unfold b; omega
  have e : b+1 = 2*k := by unfold b; omega
  have h := bernoulli b (2*k)
  rw [e] at h
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (show b*2 ≤ b+2*k by omega)) h

theorem enough_pow {j a : Nat} (hk : 0 < k) (h : a < 2^j) : Enough k (2*k*j) a := by
  have ge := Nat.pow_le_pow_left (halve hk) j
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at ge
  have pos : 0 < 2*k-1 := by omega
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos pos)) ge

end ReversalCore

/-! ## ReversalCore.Tables -/

/-! A cover of the complete binary tables with an ordered pair of starts.
Its length is exactly n^(2n+2), counting all possible assignments. -/

namespace ReversalCore

variable {A B : Type} {n : Nat}

noncomputable def assignments [DecidableEq A] (ys : List B) (d : B) :
    List A → List (A → B)
  | [] => [fun _ => d]
  | x :: xs => combine (fun y f z => if z = x then y else f z) ys (assignments ys d xs)

theorem assignments_length [DecidableEq A] (ys : List B) (d : B) (xs : List A) :
    (assignments ys d xs).length = ys.length ^ xs.length := by
  induction xs with
  | nil => simp [assignments]
  | cons x xs ih => rw [assignments,combine_length,ih,List.length_cons,Nat.pow_succ']

theorem assignments_on [DecidableEq A] (D : Cover B) (d : B) (f : A → B) (xs : List A) :
    ∃ g ∈ assignments D.elems d xs, ∀ x ∈ xs, g x = f x := by
  induction xs with
  | nil => exact ⟨_,List.mem_cons_self,by simp⟩
  | cons x xs ih =>
    obtain ⟨g,mem,ok⟩ := ih
    rw [assignments]
    refine ⟨_,mem_combine _ (D.full (f x)) mem,?_⟩
    intro z hz
    by_cases h : z = x
    · simp [h]
    simp [h,ok z ((List.mem_cons.mp hz).resolve_left h)]

noncomputable def Cover.functions (C : Cover A) (D : Cover B) (d : B) : Cover (A → B) := by
  classical
  refine ⟨assignments D.elems d C.elems,?_⟩
  intro f
  obtain ⟨g,mem,eq⟩ := assignments_on D d f C.elems
  have : g = f := funext (fun x => eq x (C.full _))
  rwa [← this]

@[simp] theorem Cover.functions_size (C : Cover A) (D : Cover B) (d : B) :
    (C.functions D d).size = D.size ^ C.size := by
  classical
  exact assignments_length _ _ _

noncomputable def requests (n : Nat) (hn : 0 < n) : Cover (Request n) :=
  let states := numbers n
  let maps := states.functions states ⟨0,hn⟩
  (bits.functions maps id).product (states.product states)

theorem requests_size (hn : 0 < n) : (requests n hn).size = n^(2*n+2) := by
  have two : bits.size = 2 := rfl
  simp only [requests,Cover.product_size,Cover.functions_size,numbers_size,two]
  rw [← Nat.pow_mul,Nat.mul_comm n 2,Nat.pow_add,show n^2 = n*n by
    rw [Nat.pow_succ,Nat.pow_one]]

theorem schedule {k t r : Nat} {X : List Word} (hn : 0 < n) (hk : 0 < k)
    (order : X.Pairwise Mark) (len : ∀ s ∈ X, s.length = k) (room : 2*(n*n) ≤ X.length)
    (enough : Enough k r (n^(2*n+2))) :
    ∃ cs : List Piece, cs.length ≤ r ∧ (∀ c ∈ cs, Passing X c) ∧
      ∀ q : Request n, Serves X t q cs := by
  rw [← requests_size hn] at enough
  obtain ⟨cs,le,pass,all⟩ := greedy hn hk order len room t r (requests n hn).elems enough
  exact ⟨cs,le,pass,fun q => all q ((requests n hn).full q)⟩

end ReversalCore

/-! ## ReversalCore.Variants -/

/-! All replacements differ at exactly one segment site. Only the data
word is changed, with the amount of padding and delimiter kept fixed. -/

namespace ReversalCore

variable {n k t : Nat} {X : List Word} {cs : List Piece} {c : Piece} {q : Request n}
  {a b z f : Word}

noncomputable def variants (X : List Word) (t : Nat) : List Piece → List Word
  | [] => []
  | c :: cs =>
    (keep X (fun u => u[c.2]? = some false)).map
      (fun u => segment t u c.2 ++ render t cs) ++
    (variants X t cs).map (fun v => piece t c ++ v)

theorem variants_length (X : List Word) (t : Nat) (cs : List Piece) :
    (variants X t cs).length ≤ cs.length * X.length := by
  induction cs with
  | nil => simp [variants]
  | cons c cs ih =>
    rw [variants,List.length_append,List.length_map,List.length_map,List.length_cons,
      Nat.succ_mul,Nat.add_comm (cs.length * X.length)]
    exact Nat.add_le_add (List.length_filter_le _ _) ih

theorem render_cons (t : Nat) (c : Piece) (cs : List Piece) :
    render t (c::cs) = piece t c ++ render t cs := List.flatMap_cons

theorem render_pass (valid : ∀ s ∈ X, Valid k t s) (pass : ∀ c ∈ cs, Passing X c) :
    Segments k t false (render t cs) := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    obtain ⟨mem,bit⟩ := pass c List.mem_cons_self
    exact .cons (valid _ mem) bit (ih (fun u hu => pass u (List.mem_cons_of_mem _ hu)))

theorem render_length (valid : ∀ s ∈ X, Valid k t s) (pass : ∀ c ∈ cs, Passing X c) :
    (render t cs).length ≤ cs.length * (2*k-1+t) := by
  induction cs with
  | nil => simp [render]
  | cons c cs ih =>
    obtain ⟨mem,bit⟩ := pass c List.mem_cons_self
    have lt := (List.getElem?_eq_some_iff.mp bit).choose
    have len := (valid _ mem).len
    rw [render_cons,List.length_append,List.length_cons,Nat.succ_mul,
      Nat.add_comm (cs.length * _),piece,segment_length]
    exact Nat.add_le_add (by omega) (ih (fun u hu => pass u (List.mem_cons_of_mem _ hu)))

theorem Flip.prepend (h : Flip k t z f) (p : Segments k t false a) :
    Flip k t (a++z) (a++f) := by
  obtain ⟨l,r,s,u,i,hl,hr,hs,hu,lo,hi,rfl,rfl⟩ := h
  exact ⟨a++l,r,s,u,i,p.append hl,hr,hs,hu,lo,hi,
    (List.append_assoc _ _ _).symm,(List.append_assoc _ _ _).symm⟩

theorem variant_flip (valid : ∀ s ∈ X, Valid k t s) (pass : ∀ c ∈ cs, Passing X c)
    (mem : f ∈ variants X t cs) : Flip k t (render t cs) f := by
  induction cs generalizing f with
  | nil => simp [variants] at mem
  | cons c cs ih =>
    obtain ⟨good,bit⟩ := pass c List.mem_cons_self
    have rest (u) (hu : u ∈ cs) := pass u (List.mem_cons_of_mem _ hu)
    rw [variants,List.mem_append] at mem
    rw [render_cons]
    rcases mem with head | tail
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp head
      obtain ⟨allowed,fail⟩ := mem_keep.mp hu
      exact ⟨[],render t cs,_,_,_,.nil,render_pass valid rest,valid _ good,valid _ allowed,
        bit,fail,rfl,rfl⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp tail
    have pc : Segments k t false (piece t c) := by
      rw [← List.append_nil (piece t c)]
      exact .cons (valid _ good) bit .nil
    exact (ih rest hv).prepend pc

theorem ends_append (q : Request n) (a b : Word) :
    ends q (a++b) = ends (advance q a) b := by simp [advance,ends,run_append]

theorem ends_suffix (eq : ends q a = ends q b) (w : Word) : ends q (a++w) = ends q (b++w) := by
  rw [ends_append,ends_append,advance,advance,eq]

theorem Serves.endpoints (serves : Serves X t q cs) :
    ∃ f ∈ variants X t cs, ends q f = ends q (render t cs) := by
  induction cs generalizing q with
  | nil => contradiction
  | cons c cs ih =>
    rw [variants,render_cons]
    rcases serves with ⟨_,u,mem,fail,eq⟩ | rest
    · have join : ends q (segment t u c.2) = ends q (piece t c) :=
        ends_suffix (ends_suffix eq _) _
      exact ⟨_,List.mem_append.mpr (.inl
        (List.mem_map.mpr ⟨u,mem_keep.mpr ⟨mem,fail⟩,rfl⟩)),ends_suffix join _⟩
    obtain ⟨v,hv,e⟩ := ih rest
    exact ⟨_,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨v,hv,rfl⟩)),
      by rw [ends_append,ends_append]; exact e⟩

theorem replacement_of_schedule (all : ∀ q : Request n, Serves X t q cs) :
    Replacement n (render t cs) (variants X t cs) := by
  intro T x y
  obtain ⟨f,mem,eq⟩ := (all (T,x,y)).endpoints
  exact ⟨f,mem,congrArg Prod.fst eq,congrArg Prod.snd eq⟩

theorem Replacement.nonempty {F : List Word} (r : Replacement n z F) (hn : 0 < n) :
    F ≠ [] := by
  obtain ⟨f,h,_⟩ := r (fun _ x => x) ⟨0,hn⟩ ⟨0,hn⟩
  exact List.ne_nil_of_mem h

theorem replacement_lemma {r : Nat} (hn : 0 < n) (hk : 2 ≤ k)
    (room : 2*(n*n) ≤ (members k t).length) (enough : Enough k r (n^(2*n+2))) :
    ∃ (z : Word) (F : List Word), Family k t z F ∧ Replacement n z F ∧
      z.length ≤ r*(2*k-1+t) ∧ F.length ≤ r*(members k t).length := by
  have valid (s) (mem : s ∈ members k t) := members_valid hk mem
  obtain ⟨cs,le,p,all⟩ := schedule (t := t) hn (by omega) (members_order k t)
    (fun s mem => (valid s mem).len) room enough
  have rep := replacement_of_schedule all
  exact ⟨_,_,⟨render_pass valid p,rep.nonempty hn,fun _ m => variant_flip valid p m⟩,rep,
    Nat.le_trans (render_length valid p) (Nat.mul_le_mul_right _ le),
    Nat.le_trans (variants_length _ _ _) (Nat.mul_le_mul_right _ le)⟩

end ReversalCore

/-! ## ReversalCore.Parameters -/

/-! Integer parameters. The exact segment budget can also be supplied
through the condition Enough, without choosing any logarithm convention. -/

namespace ReversalCore

variable {n a b : Nat}

theorem log_exists (a : Nat) : ∃ j, a ≤ 2^j ∧ ∀ i, a ≤ 2^i → j ≤ i :=
  least_nat ⟨a,Nat.le_of_lt Nat.lt_two_pow_self⟩

noncomputable def lg (a : Nat) := Classical.choose (log_exists a)

theorem lg_ge (a : Nat) : a ≤ 2^lg a := (Classical.choose_spec (log_exists a)).1

theorem lg_le (h : a ≤ 2^b) : lg a ≤ b := (Classical.choose_spec (log_exists a)).2 b h

theorem lg_self (a : Nat) : lg a ≤ a := lg_le (Nat.le_of_lt Nat.lt_two_pow_self)

theorem lg_close (ha : 0 < a) : 2^lg a ≤ 2*a := by
  cases h : lg a with
  | zero => simp; omega
  | succ j =>
    have prev : ¬ a ≤ 2^j := by
      intro e
      have := lg_le e
      omega
    rw [Nat.pow_succ]
    omega

noncomputable def width (n : Nat) := lg (n*n) + 4
noncomputable def delimiter (n : Nat) := lg (8 * width n)
noncomputable def states (n : Nat) := width n + 2 * delimiter n + 7
noncomputable def steps (n : Nat) := 2 * width n * ((2*n+2)*lg n+1)

theorem width_low (hn : 2 ≤ n) : 6 ≤ width n := by
  have ge := lg_ge (n*n)
  have four : 4 ≤ n*n := Nat.mul_le_mul hn hn
  unfold width
  cases e : lg (n*n) with
  | zero => rw [e] at ge; simp at ge; omega
  | succ j =>
    cases j with
    | zero => rw [e] at ge; simp at ge; omega
    | succ j => omega

theorem width_high (n : Nat) : width n ≤ 2*lg n + 4 := by
  have h := Nat.mul_le_mul (lg_ge n) (lg_ge n)
  rw [← Nat.pow_add] at h
  have := lg_le h
  unfold width
  omega

theorem delimiter_bounds (hn : 2 ≤ n) : 2 ≤ delimiter n ∧ delimiter n ≤ width n := by
  have low := width_low hn
  refine ⟨?_,lg_le (room_from_six low)⟩
  have h : 8 * width n ≤ 2^delimiter n := lg_ge _
  cases e : delimiter n with
  | zero => rw [e] at h; simp at h; omega
  | succ j =>
    cases j with
    | zero => rw [e] at h; simp at h; omega
    | succ j => omega

theorem state_bound (hn : 2 ≤ n) : states n ≤ 2*lg n + 2*lg (lg n) + 23 := by
  have pos : 1 ≤ lg n := by
    have h := lg_ge n
    cases e : lg n with
    | zero => rw [e] at h; simp at h; omega
    | succ j => omega
  have w := width_high n
  have upper : 8 * width n ≤ 2^(6+lg (lg n)) := by
    rw [Nat.pow_add]
    change 8 * width n ≤ 64*2^lg (lg n)
    have := lg_ge (lg n)
    omega
  have d : delimiter n ≤ 6+lg (lg n) := lg_le upper
  unfold states
  omega

theorem pool_bounds (hn : 2 ≤ n) :
    2*(n*n) ≤ (members (width n) (delimiter n)).length ∧
    (members (width n) (delimiter n)).length ≤ 32*(n*n) := by
  have hk := width_low hn
  obtain ⟨ht,le⟩ := delimiter_bounds hn
  constructor
  · apply Nat.le_trans _ (many (by omega) (by omega) le (lg_ge _))
    rw [width,show lg (n*n)+4-3 = lg (n*n)+1 by omega,Nat.pow_succ]
    have := lg_ge (n*n)
    omega
  · apply Nat.le_trans (members_upper _ _)
    rw [width,Nat.pow_add]
    change 2^lg (n*n)*16 ≤ 32*(n*n)
    have := lg_close (Nat.mul_pos (by omega : 0 < n) (by omega : 0 < n))
    omega

theorem enough_steps (hn : 2 ≤ n) : Enough (width n) (steps n) (n^(2*n+2)) := by
  have hk := width_low hn
  apply enough_pow (by omega)
  have le := Nat.pow_le_pow_left (lg_ge n) (2*n+2)
  rw [← Nat.pow_mul,Nat.mul_comm (lg n)] at le
  have grow (i : Nat) : 2^i < 2^(i+1) := by
    rw [Nat.pow_succ]
    have := Nat.pow_pos (n := i) (by decide : 0 < 2)
    omega
  exact Nat.lt_of_le_of_lt le (grow _)

theorem common_replacement (hn : 2 ≤ n) :
    ∃ (z : Word) (F : List Word), Family (width n) (delimiter n) z F ∧ Replacement n z F ∧
      z.length ≤ steps n*(2*width n-1+delimiter n) ∧ F.length ≤ steps n*(32*(n*n)) := by
  obtain ⟨low,high⟩ := pool_bounds hn
  have hk := width_low hn
  obtain ⟨z,F,fmt,rep,len,num⟩ :=
    replacement_lemma (by omega) (by omega) low (enough_steps hn)
  exact ⟨z,F,fmt,rep,len,Nat.le_trans num (Nat.mul_le_mul_left _ high)⟩

end ReversalCore

/-! ## ReversalCore.Polynomial -/

/-! Conservative absolute exponents for the application of the short-return
hypothesis. The alphabet includes both tag choices for each list entry. -/

namespace ReversalCore

variable {n : Nat}

theorem four_width (hn : 2 ≤ n) : width n ≤ 4*n := by
  have := width_high n
  have := lg_self n
  omega

theorem steps_bound (hn : 2 ≤ n) : steps n ≤ 32*n^3 := by
  have sq : 1 ≤ n*n := Nat.mul_le_mul (by omega : 1 ≤ n) (by omega : 1 ≤ n)
  have f : (2*n+2)*lg n + 1 ≤ 4*(n*n) := by
    have le := Nat.mul_le_mul (by omega : 2*n+2 ≤ 3*n) (lg_self n)
    rw [Nat.mul_assoc] at le
    omega
  calc
    steps n ≤ (8*n)*(4*(n*n)) :=
      Nat.mul_le_mul (by have := four_width hn; omega : 2*width n ≤ 8*n) f
    _ = 32*n^3 := by
      change _ = (8*4)*n^3
      rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_one]
      ac_rfl

theorem alphabet_bound (hn : 2 ≤ n) : 2*(steps n*(32*(n*n))) ≤ n^16 := by
  calc
    _ ≤ 2*((32*n^3)*(32*(n*n))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (steps_bound hn))
    _ = 2^11 * n^5 := by
      change _ = (2*32*32)*n^(3+2)
      rw [Nat.pow_add,show n^2 = n*n by rw [Nat.pow_succ,Nat.pow_one]]
      ac_rfl
    _ ≤ _ := by
      rw [show (16:Nat) = 11+5 by rfl,Nat.pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 11)

theorem block_bound (hn : 2 ≤ n) :
    delimiter n + 5 + steps n*(2*width n-1+delimiter n) ≤ n^13 := by
  have w := four_width hn
  have d := (delimiter_bounds hn).2
  have large : n ≤ n^4 := by
    simpa using Nat.pow_le_pow_right (n := n) (by omega) (by decide : 1 ≤ 4)
  calc
    _ ≤ 7*n + (32*n^3)*(12*n) :=
      Nat.add_le_add (by omega) (Nat.mul_le_mul (steps_bound hn) (by omega))
    _ = 7*n + 384*n^4 := by
      change _ = 7*n + (32*12)*n^(3+1)
      rw [Nat.pow_succ n 3]
      ac_rfl
    _ ≤ 2^9*n^4 := by change _ ≤ 512*n^4; omega
    _ ≤ _ := by
      rw [show (13:Nat) = 9+4 by rfl,Nat.pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 9)

theorem polynomial_replacement (hn : 2 ≤ n) :
    ∃ (z : Word) (F : List Word), Family (width n) (delimiter n) z F ∧ Replacement n z F ∧
      delimiter n + 5 + z.length ≤ n^13 ∧ 2*F.length ≤ n^16 := by
  obtain ⟨z,F,fmt,rep,len,num⟩ := common_replacement hn
  exact ⟨z,F,fmt,rep,Nat.le_trans (Nat.add_le_add_left len _) (block_bound hn),
    Nat.le_trans (Nat.mul_le_mul_left _ num) (alphabet_bound hn)⟩

end ReversalCore

/-! ## ReversalCore.Uniform -/

/-! The two mathematical inputs are separated from the finite transfer.
No length estimate for identities or common returns is built into them. -/

namespace ReversalCore

variable {n h L B r b : Nat} {a c : Word}

/-- A length budget for the common return on every nonempty alphabet
of size at most n^16. Only returns after individual letters are used. -/
def ShortReturns (n B : Nat) :=
  ∀ (A : Type) (C : Cover A), Nonempty A → C.size ≤ n^16 →
    ∃ W : List A, W.length ≤ B ∧ CommonReturn n W

def HasIdentity (n h : Nat) :=
  ∃ (a b : Word), Identity n a b ∧ a.length = h

theorem shortest_exists (n : Nat) :
    ∃ h, HasIdentity n h ∧ ∀ j, HasIdentity n j → h ≤ j :=
  least_nat ⟨_,_,_,factorial_identity n,rfl⟩

noncomputable def hS (n : Nat) := Classical.choose (shortest_exists n)

theorem hS_spec (n : Nat) :
    HasIdentity n (hS n) ∧ ∀ j, HasIdentity n j → hS n ≤ j :=
  Classical.choose_spec (shortest_exists n)

theorem Identity.positive (id : Identity n a c) : 0 < a.length := by
  apply Nat.lt_of_not_ge
  intro h
  have zero : a.length = 0 := by omega
  have zero' := id.len.symm.trans zero
  exact id.diff ((List.length_eq_zero_iff.mp zero).trans (List.length_eq_zero_iff.mp zero').symm)

theorem hS_bounds (n : Nat) : 1 ≤ hS n ∧ hS n ≤ factorial n := by
  obtain ⟨⟨a,b,id,e⟩,le⟩ := hS_spec n
  exact ⟨e ▸ id.positive,le _ ⟨_,_,factorial_identity n,List.length_replicate⟩⟩

theorem threshold_le (ph : 1 ≤ h) (hb : b ≤ n^13) (hr : r ≤ B) :
    threshold h b r ≤ h*((2*B+1)*n^13) := by
  let d := n^13
  have one : r*b ≤ B*d := Nat.mul_le_mul hr hb
  have two : r*b ≤ h*(B*d) := by
    exact Nat.le_trans one (Nat.le_mul_of_pos_left _ ph)
  calc
    threshold h b r ≤ h*(B*d) + h*(d + B*d) :=
      Nat.add_le_add two (Nat.mul_le_mul_left _ (Nat.add_le_add hb one))
    _ = h*((2*B+1)*n^13) := by
      rw [← Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_assoc 2 B]
      unfold d
      congr 1
      omega

theorem from_identity (hn : 2 ≤ n) (returns : ShortReturns n B) (id : Identity n a c)
    (room : a.length * ((2*B+1)*n^13) ≤ L) :
    ∃ u v, Witness n (states n) L u v := by
  obtain ⟨z,F,fmt,rep,len,num⟩ := polynomial_replacement hn
  let C := bits.product (numbers F.length)
  have size : C.size ≤ n^16 := by
    unfold C
    rw [Cover.product_size,numbers_size]
    exact num
  have ne : Nonempty (Silent F) :=
    ⟨false,⟨0,List.length_pos_iff.mpr fmt.nonempty⟩⟩
  obtain ⟨W,le,ret⟩ := returns (Silent F) C ne size
  have wk := width_low hn
  exact transfer_threshold (by omega) (delimiter_bounds hn).1 fmt rep ret id
    (Nat.le_trans (threshold_le id.positive len le) room)

/-- Exact prescribed length, with the shortest equal-length permutation
identity. A bound on hS is needed only to make this threshold smaller. -/
theorem exact_length (hn : 2 ≤ n) (returns : ShortReturns n B)
    (room : hS n * ((2*B+1)*n^13) ≤ L) :
    ∃ u v, Witness n (states n) L u v := by
  obtain ⟨a,c,id,e⟩ := (hS_spec n).1
  apply from_identity hn returns id
  rwa [e]

end ReversalCore

/-! ## ReversalCore.Costs -/

/-! Exact ordered costs, including attainment. A bounded tape witnesses
finiteness for every pair in the domain of the fixed-length maximum. -/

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

theorem Witness.costs (h : Witness n q L u v) :
    ∃ D d R, IsD u v D ∧ IsN u v d ∧ IsD u.reverse v.reverse R ∧
      n < D ∧ R ≤ q ∧ d ≤ q ∧ n < 2^d := by
  obtain ⟨D,d,hD,hd⟩ := ReversalCore.costs h.left h.right h.distinct
  obtain ⟨R,hR⟩ := least_nat (P := fun i => DAtMost i u.reverse v.reverse) ⟨_,h.read⟩
  have forward : n < D := by
    obtain ⟨A,sep⟩ := hD.attained
    exact Nat.lt_of_not_ge (fun le => h.bounds.forward ⟨D,le,A,sep⟩)
  exact ⟨D,d,R,hD,hd,hR,forward,hR.2 _ h.read,hd.2 _ h.bounds.small,h.bounds.lower d hd.1⟩

end ReversalCore

/-! ## ReversalCore.Ratio -/

/-! No real-number library is required for the maximum H(L).
Denominators are positive, and comparisons are by cross multiplication. -/

namespace ReversalCore

variable {L n B q D d : Nat} {u v : Word}

def Candidate (L D d : Nat) :=
  ∃ (u v : Word), u.length = L ∧ v.length = L ∧ u ≠ v ∧ IsD u v D ∧ IsN u v d

def IsH (L D d : Nat) := Candidate L D d ∧ ∀ x y, Candidate L x y → x*d ≤ D*y

theorem Candidate.positive (h : Candidate L D d) : 0 < d := by
  obtain ⟨_,_,_,_,_,_,hd⟩ := h
  exact hd.positive

noncomputable def candidatesAt (L : Nat) : List (Nat × Nat) :=
  let ns := List.range ((tapeCover L).size + 1)
  keep (combine Prod.mk ns ns) (fun p => Candidate L p.1 p.2)

theorem candidate_mem (h : Candidate L D d) : (D,d) ∈ candidatesAt L := by
  refine mem_keep.mpr ⟨?_,h⟩
  obtain ⟨u,v,lu,lv,ne,hD,hd⟩ := h
  exact mem_combine Prod.mk
    (List.mem_range.mpr (Nat.lt_succ_of_le (hD.2 _ (dfa_finite lu lv ne))))
    (List.mem_range.mpr (Nat.lt_succ_of_le (hd.2 _ (nfa_finite lu lv ne))))

private theorem ratio_trans {a b c d e f : Nat} (hd : 0 < d)
    (left : a*d ≤ c*b) (right : c*f ≤ e*d) : a*f ≤ e*b := by
  apply Nat.le_of_mul_le_mul_left _ hd
  calc
    d*(a*f) = (a*d)*f := by ac_rfl
    _ ≤ (c*b)*f := Nat.mul_le_mul_right _ left
    _ = (c*f)*b := by ac_rfl
    _ ≤ (e*d)*b := Nat.mul_le_mul_right _ right
    _ = d*(e*b) := by ac_rfl

private theorem best (ps : List (Nat × Nat))
    (valid : ∀ p ∈ ps, Candidate L p.1 p.2) (seed : Candidate L D d) :
    ∃ x y, Candidate L x y ∧ D*y ≤ x*d ∧ ∀ p ∈ ps, p.1*y ≤ x*p.2 := by
  induction ps with
  | nil => exact ⟨D,d,seed,Nat.le_refl _,by simp⟩
  | cons p ps ih =>
    obtain ⟨x,y,c,ge,top⟩ := ih (fun a ha => valid a (List.mem_cons_of_mem _ ha))
    by_cases h : p.1*y ≤ x*p.2
    · refine ⟨x,y,c,ge,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | m
      · exact h
      exact top a m
    have le := Nat.le_of_not_ge h
    refine ⟨p.1,p.2,valid p List.mem_cons_self,ratio_trans c.positive ge le,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | m
    · exact Nat.le_refl _
    exact ratio_trans c.positive (top a m) le

theorem maximum_of_candidate (seed : Candidate L D d) : ∃ x y, IsH L x y := by
  obtain ⟨x,y,c,_,top⟩ := best (candidatesAt L) (fun _ m => (mem_keep.mp m).2) seed
  exact ⟨x,y,c,fun _ _ h => top _ (candidate_mem h)⟩

theorem H_exists (pos : 0 < L) : ∃ x y, IsH L x y := by
  have ne : List.replicate L false ≠ List.replicate L true := by
    cases L with
    | zero => omega
    | succ i => simp [List.replicate_succ]
  obtain ⟨x,y,hx,hy⟩ := costs List.length_replicate List.length_replicate ne
  exact maximum_of_candidate ⟨_,_,List.length_replicate,List.length_replicate,ne,hx,hy⟩

theorem Witness.ratio (w : Witness n q L u v) : ∃ x y, IsH L x y ∧ n*y < x*q := by
  obtain ⟨D,d,_,hd,hn,_,large,_,small,_⟩ := w.costs
  have c : Candidate L D d := ⟨u,v,w.left,w.right,w.distinct,hd,hn⟩
  obtain ⟨x,y,h⟩ := maximum_of_candidate c
  exact ⟨x,y,h,Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right large h.1.positive)
    (Nat.le_trans (h.2 _ _ c) (Nat.mul_le_mul_left _ small))⟩

/-- Under the common-return budget alone, H(L) > n / states(n) at
each prescribed length above the displayed finite threshold. -/
theorem ratio_bound (hn : 2 ≤ n) (returns : ShortReturns n B)
    (room : hS n * ((2*B+1)*n^13) ≤ L) :
    ∃ D d, IsH L D d ∧ n*d < D*states n := by
  obtain ⟨_,_,w⟩ := exact_length hn returns room
  exact w.ratio

end ReversalCore

/-! ## ReversalCore.Comparison -/

/-! Section 6 uses only the hardness of a *single* pair. Neither an
assumption of maximality nor an identification of the two maxima is needed. -/

namespace ReversalCore

variable {a b : Word} {n L B : Nat}

theorem indistinguishable (hard : ¬ DAtMost n a b) : EqualAction (Fin n) a b := by
  intro T x
  exact Classical.byContradiction fun diff =>
    hard (distinguish (numbers n) (by simp) T x diff)

theorem identity_from_pair (len : a.length = b.length) (diff : a ≠ b)
    (hard : ¬ DAtMost n a b) : Identity n a b :=
  ⟨diff,len,fun T _ => indistinguishable hard T⟩

theorem comparison (hn : 2 ≤ n) (len : a.length = b.length) (diff : a ≠ b)
    (cost : IsD a b (n+1)) (returns : ShortReturns n B)
    (room : a.length * ((2*B+1)*n^13) ≤ L) :
    ∃ D d, IsH L D d ∧ n*d < D*states n := by
  have hard : ¬ DAtMost n a b := fun h => Nat.not_succ_le_self n (cost.2 n h)
  obtain ⟨_,_,w⟩ := from_identity hn returns (identity_from_pair len diff hard) room
  exact w.ratio

end ReversalCore
