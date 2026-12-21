import WSA.Ambiguity

/-! Working inside useful states and strongly connected components. -/
namespace WSA
open ReversalCore
open scoped Classical
noncomputable section

variable {Q : Type} {T : Tab Q} {A : ReversalCore.NFA Q} {S : Set Q}
  {i j k : Q} {u v w : Word} {n : ℕ}

def inside (T : Tab Q) (S : Set Q) : Tab S := fun b x y => T b x.val y.val

def Between (T : Tab Q) (S : Set Q) : Prop :=
  ∀ ⦃i j k⦄, i ∈ S → k ∈ S → Reach T i j → Reach T j k → j ∈ S

theorem between_scc (T : Tab Q) (x : Q) : Between T (SCC T x) := by
  intro i j k hi hk a b
  exact ⟨hi.1.trans a,b.trans hk.2⟩

theorem between_useful (A : ReversalCore.NFA Q) : Between A.table (Useful A) := by
  intro i j k hi hk a b
  obtain ⟨y,f,c⟩ := hk.2
  exact ⟨hi.1.trans a,y,f,b.trans c⟩

theorem inside_path (w : Word) (x y : S) (h : Path (inside T S) w x y) :
    Path T w x.val y.val := by
  induction w generalizing x with
  | nil => exact congrArg Subtype.val h
  | cons b w ih =>
    obtain ⟨z,e,t⟩ := h
    exact ⟨z.val,e,ih z t⟩

theorem Between.path (h : Between T S) (w : Word) (x y : S) :
    Path (inside T S) w x y ↔ Path T w x.val y.val := by
  refine ⟨inside_path _ _ _,?_⟩
  induction w generalizing x with
  | nil => exact Subtype.ext
  | cons b w ih =>
    rintro ⟨z,e,t⟩
    have hz : z ∈ S := h x.property y.property
      ⟨[b],by rw [path_bit]; exact e⟩ ⟨w,t⟩
    exact ⟨⟨z,hz⟩,e,ih ⟨z,hz⟩ t⟩

theorem Between.reach (h : Between T S) (x y : S) :
    Reach (inside T S) x y ↔ Reach T x.val y.val :=
  exists_congr fun w => h.path w x y

theorem strong_scc (T : Tab Q) (x : Q) : Strong (inside T (SCC T x)) := by
  intro i j
  exact ((between_scc T x).reach i j).mpr (i.property.2.trans j.property.1)

theorem scc_self (T : Tab Q) (x : Q) : x ∈ SCC T x :=
  ⟨Reach.refl _,Reach.refl _⟩

def trim (A : ReversalCore.NFA Q) (h : A.start ∈ Useful A) :
    ReversalCore.NFA (Useful A) :=
  ⟨⟨A.start,h⟩,fun i => A.final i.val,inside A.table (Useful A)⟩

theorem start_useful (a : A.accepts w) : A.start ∈ Useful A := by
  obtain ⟨j,f,p⟩ := a
  exact ⟨Reach.refl _,j,f,w,p⟩

theorem trim_accept (A : ReversalCore.NFA Q) (h : A.start ∈ Useful A) (w : Word) :
    (trim A h).accepts w ↔ A.accepts w := by
  constructor
  · rintro ⟨y,f,p⟩
    exact ⟨y.val,f,inside_path _ _ _ p⟩
  · rintro ⟨y,f,p⟩
    have hy : y ∈ Useful A := ⟨⟨w,p⟩,y,f,Reach.refl _⟩
    exact ⟨⟨y,hy⟩,f,((between_useful A).path _ _ _).mpr p⟩

theorem trim_trimmed (A : ReversalCore.NFA Q) (h : A.start ∈ Useful A) :
    Trimmed (trim A h) := by
  intro x
  obtain ⟨r,y,f,s⟩ := x.property
  have hy : y ∈ Useful A := ⟨r.trans s,y,f,Reach.refl _⟩
  exact ⟨((between_useful A).reach _ _).mpr r,⟨y,hy⟩,f,
    ((between_useful A).reach _ _).mpr s⟩

variable [Fintype Q]

theorem sum_inject_le {P : Type} [Fintype P] (e : P → Q) (inj : Function.Injective e)
    (f : P → ℕ) (g : Q → ℕ) (le : ∀ i, f i ≤ g (e i)) :
    ∑ i, f i ≤ ∑ j, g j := by
  calc
    ∑ i, f i ≤ ∑ i, g (e i) := Finset.sum_le_sum (fun i _ => le i)
    _ = ∑ j ∈ Finset.univ.image e, g j :=
      (Finset.sum_image (f := g) (fun _ _ _ _ h => inj h)).symm
    _ ≤ ∑ j, g j := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem inside_val_le (T : Tab Q) (S : Set Q) (w : Word) (x y : S) :
    val (inside T S) w x y ≤ val T w x.val y.val := by
  induction w generalizing x with
  | nil =>
    by_cases h : x = y
    · simp [Matrix.one_apply,h]
    · simp [Matrix.one_apply,h]
  | cons b w ih =>
    rw [val_cons,val_cons,Matrix.mul_apply,Matrix.mul_apply]
    apply sum_inject_le Subtype.val Subtype.val_injective
    intro z
    exact Nat.mul_le_mul_left _ (ih z)

theorem EU.inside (e : EU T) (S : Set Q) : EU (WSA.inside T S) := by
  intro w i j
  exact (inside_val_le T S w i j).trans (e _ _ _)

theorem Poly.trim (p : Poly A) (h : A.start ∈ Useful A) : Poly (WSA.trim A h) := by
  obtain ⟨C,d,p⟩ := p
  refine ⟨C,d,fun w => le_trans ?_ (p w)⟩
  unfold acceptCount
  apply sum_inject_le Subtype.val Subtype.val_injective
  intro z
  by_cases f : A.final z.val
  · simpa only [WSA.trim,if_pos f] using
      inside_val_le A.table (Useful A) w ⟨A.start,h⟩ z
  · simp [WSA.trim,f]

theorem card_inside (S : Set Q) : Fintype.card S ≤ Fintype.card Q :=
  Fintype.card_le_of_injective Subtype.val Subtype.val_injective

theorem Poly.component (p : Poly A) (hx : i ∈ Useful A) :
    EU (inside A.table (SCC A.table i)) := by
  intro w x y
  have h := Useful.of_around hx x.property.1 x.property.2
  have back := y.property.2.trans x.property.1
  exact (inside_val_le _ _ _ _ _).trans (p.returning h back w)

/-- It suffices to compare the edges with endpoints that can reach each other. -/
def LocalLE (T : Tab Q) (u v : Word) : Prop :=
  ∀ i j, Reach T j i → Path T u i j → Path T v i j

omit [Fintype Q] in
theorem local_of_scc (h : ∀ i, Path (inside T (SCC T i)) u ≤ Path (inside T (SCC T i)) v) :
    LocalLE T u v := by
  intro i j back a
  let x : SCC T i := ⟨i,scc_self T i⟩
  let y : SCC T i := ⟨j,⟨u,a⟩,back⟩
  exact inside_path _ x y (h i x y (((between_scc T i).path u x y).mpr a))

def AgreeEU (n : ℕ) (u v : Word) : Prop :=
  ∀ (Q : Type) [Fintype Q], Fintype.card Q ≤ n → ∀ T : Tab Q, EU T → val T u = val T v

theorem AgreeEU.paths (h : AgreeEU n u v) (size : Fintype.card Q ≤ n) (e : EU T) :
    Path T u = Path T v := by
  funext i j
  exact propext (by rw [← support,← support,h Q size T e])

theorem AgreeEU.localLE (h : AgreeEU n u v) (size : Fintype.card Q ≤ n)
    (p : Poly A) (ht : Trimmed A) : LocalLE A.table u v :=
  local_of_scc fun i => le_of_eq (h.paths ((card_inside _).trans size) (p.component (ht i)))

def PolyLE (n : ℕ) (u v : Word) : Prop :=
  ∀ (Q : Type) [Fintype Q], Fintype.card Q ≤ n →
    ∀ A : ReversalCore.NFA Q, Poly A → Trimmed A → Path A.table u ≤ Path A.table v

def PolyEq (n : ℕ) (u v : Word) : Prop := PolyLE n u v ∧ PolyLE n v u

theorem PolyLE.suffix (h : PolyLE n u v) (w : Word) : PolyLE n (u ++ w) (v ++ w) := by
  intro Q _ ss B p t
  rw [path_append,path_append]
  exact comp_mono (h Q ss B p t) le_rfl

theorem PolyEq.suffix (h : PolyEq n u v) (w : Word) : PolyEq n (u ++ w) (v ++ w) :=
  ⟨h.1.suffix w,h.2.suffix w⟩

theorem PolyLE.accept (h : PolyLE n u v) (size : Fintype.card Q ≤ n)
    (p : Poly A) (a : A.accepts u) : A.accepts v := by
  have s := start_useful a
  obtain ⟨y,f,r⟩ := (trim_accept A s u).mpr a
  have le := h _ ((card_inside _).trans size) (trim A s) (p.trim s) (trim_trimmed A s)
  exact (trim_accept A s v).mp ⟨y,f,le _ _ r⟩

theorem PolyLE.excludes (h : PolyLE n u v) : ¬ PAtMost n u v := by
  rintro ⟨q,le,A,p,a,r⟩
  exact r (h.accept (by simpa using le) p a)

theorem PolyLE.lower (h : PolyLE n u v) {p : ℕ} (a : IsP u v p) : n < p := by
  by_contra! e
  obtain ⟨q,le,A,pol,sep⟩ := a.1
  exact h.excludes ⟨q,le.trans e,A,pol,sep⟩

end
end WSA
