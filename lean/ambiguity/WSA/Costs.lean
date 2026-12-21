import WSA.Lift
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Lattice

/-! Ordered minima, partial subset construction, and the promised cost comparisons. -/

namespace WSA
open ReversalCore
open scoped Classical
noncomputable section

variable {Q Z : Type} {T : Tab Q} {u v w : Word} {n q : ℕ}

def d (u v : Word) : ℕ := sInf {n | NAtMost n u v}
def p (u v : Word) : ℕ := sInf {n | PAtMost n u v}
def D (u v : Word) : ℕ := sInf {n | DAtMost n u v}

theorem d_le (h : NAtMost n u v) : d u v ≤ n := Nat.sInf_le h
theorem p_le (h : PAtMost n u v) : p u v ≤ n := Nat.sInf_le h
theorem D_le (h : DAtMost n u v) : D u v ≤ n := Nat.sInf_le h

theorem finite_D (h : u ≠ v) : ∃ n, DAtMost n u v := by
  let L := max u.length v.length
  let x : Tape L := ⟨[],by simp⟩
  refine ⟨_,distinguish (tapeCover L) le_rfl (record L) x ?_⟩
  intro eq
  have e := congrArg Subtype.val eq
  rw [record_run u x (by simp [x,L]),record_run v x (by simp [x,L])] at e
  exact h (by simpa [x] using e)

def PartialTable (T : Tab Q) : Prop :=
  ∀ b i j k, T b i j → T b i k → j = k

theorem PartialTable.unique (h : PartialTable T) (w : Word) (i j : Q) :
    Subsingleton (Runs T w i j) := by
  induction w generalizing i with
  | nil => rw [Runs]; infer_instance
  | cons b w ih =>
    rw [Runs]
    constructor
    rintro ⟨x,hx,s⟩ ⟨y,hy,t⟩
    have e := h b i x y hx.down hy.down
    subst y
    have : s = t := (ih x).elim _ _
    subst t
    rw [Subsingleton.elim hx hy]

theorem PartialTable.eu [Fintype Q] (h : PartialTable T) : EU T :=
  EU.of_unique h.unique

theorem EU.poly [Fintype Q] {A : ReversalCore.NFA Q} (h : EU A.table) : Poly A := by
  refine ⟨Fintype.card Q,0,fun w => ?_⟩
  simp only [pow_zero,mul_one,acceptCount]
  calc
    _ ≤ ∑ _ : Q, 1 := Finset.sum_le_sum (fun y _ => by
      split
      · exact h w A.start y
      · exact Nat.zero_le _)
    _ = _ := by simp

def detNFA (A : ReversalCore.DFA Q) : ReversalCore.NFA Q :=
  ⟨A.start,A.final,fun b i j => A.table b i = j⟩

theorem det_accept (A : ReversalCore.DFA Q) (w : Word) :
    (detNFA A).accepts w ↔ A.accepts w := by
  have path (i j : Q) (v : Word) : Path (detNFA A).table v i j ↔ run A.table v i = j := by
    induction v generalizing i with
    | nil => rfl
    | cons b v ih =>
      rw [Path]
      change (∃ z, A.table b i = z ∧ Path (detNFA A).table v z j) ↔ _
      simp only [ih,run_cons,exists_eq_left']
  change (∃ i, A.final i ∧ Path (detNFA A).table w A.start i) ↔ _
  simp [path,ReversalCore.DFA.accepts]

theorem D_to_P (h : DAtMost n u v) : PAtMost n u v := by
  obtain ⟨k,le,A,hu,hv⟩ := h
  have e : PartialTable (detNFA A).table := fun _ _ _ _ a b => a.symm.trans b
  exact ⟨k,le,detNFA A,EU.poly e.eu,(det_accept A _).mpr hu,
    fun r => hv ((det_accept A _).mp r)⟩

theorem P_to_N (h : PAtMost n u v) : NAtMost n u v := by
  obtain ⟨k,le,A,_,sep⟩ := h
  exact ⟨k,le,A,sep⟩

theorem D_spec (h : u ≠ v) : IsD u v (D u v) :=
  ⟨Nat.sInf_mem (show {k | DAtMost k u v}.Nonempty from finite_D h),fun _ => D_le⟩

theorem p_spec (h : u ≠ v) : IsP u v (p u v) :=
  ⟨Nat.sInf_mem (show {k | PAtMost k u v}.Nonempty from ⟨_,D_to_P (D_spec h).1⟩),fun _ => p_le⟩

theorem d_spec (h : u ≠ v) : IsN u v (d u v) :=
  ⟨Nat.sInf_mem (show {k | NAtMost k u v}.Nonempty from ⟨_,P_to_N (p_spec h).1⟩),fun _ => d_le⟩

theorem D_symm (u v : Word) : D u v = D v u := by
  by_cases h : u = v
  · rw [h]
  exact le_antisymm (D_le (D_spec (Ne.symm h)).1.symm) (D_le (D_spec h).1.symm)

theorem IsP.attained (h : IsP u v n) :
    ∃ A : ReversalCore.NFA (Fin n), Poly A ∧ A.separates u v := by
  obtain ⟨r,le,A,g,sep⟩ := h.1
  have e := le_antisymm le (h.2 r ⟨r,le_rfl,A,g,sep⟩)
  subst r
  exact ⟨A,g,sep⟩

theorem cost_chain (h : u ≠ v) :
    d u v ≤ p u v ∧ p u v ≤ D u v ∧ D u v ≤ 2^d u v :=
  ⟨d_le (P_to_N (p_spec h).1), p_le (D_to_P (D_spec h).1),
    D_le (d_spec h).1.determinize⟩

def relabel (A : ReversalCore.NFA Q) (e : Q ≃ Z) : ReversalCore.NFA Z :=
  ⟨e A.start,fun j => A.final (e.symm j),fun b i j => A.table b (e.symm i) (e.symm j)⟩

theorem relabel_path (A : ReversalCore.NFA Q) (e : Q ≃ Z) (w : Word) (i j : Q) :
    Path (relabel A e).table w (e i) (e j) ↔ Path A.table w i j := by
  induction w generalizing i with
  | nil => simp [Path]
  | cons b w ih =>
    rw [Path,Path]
    constructor
    · rintro ⟨z,a,t⟩
      obtain ⟨k,rfl⟩ := e.surjective z
      exact ⟨k,by simpa [relabel] using a,(ih k).mp t⟩
    · rintro ⟨k,a,t⟩
      exact ⟨e k,by simpa [relabel] using a,(ih k).mpr t⟩

theorem relabel_accept (A : ReversalCore.NFA Q) (e : Q ≃ Z) (w : Word) :
    (relabel A e).accepts w ↔ A.accepts w := by
  constructor
  · rintro ⟨z,f,r⟩
    obtain ⟨j,rfl⟩ := e.surjective z
    exact ⟨j,by simpa [relabel] using f,(relabel_path A e w _ j).mp r⟩
  · rintro ⟨j,f,r⟩
    exact ⟨e j,by simpa [relabel] using f,(relabel_path A e w _ j).mpr r⟩

theorem nfa_bound [Fintype Q] (A : ReversalCore.NFA Q) (sep : A.separates u v) :
    NAtMost (Fintype.card Q) u v := by
  let e := Fintype.equivFin Q
  exact ⟨_,le_rfl,relabel A e,(relabel_accept A e u).mpr sep.1,
    fun h => sep.2 ((relabel_accept A e v).mp h)⟩

theorem partial_bound [Fintype Q] (A : ReversalCore.NFA Q) (h : PartialTable A.table)
    (sep : A.separates u v) : PAtMost (Fintype.card Q) u v := by
  let e := Fintype.equivFin Q
  have hp : PartialTable (relabel A e).table :=
    fun b i j k x y => e.symm.injective (h b _ _ _ x y)
  exact ⟨_,le_rfl,relabel A e,EU.poly hp.eu,(relabel_accept A e u).mpr sep.1,
    fun a => sep.2 ((relabel_accept A e v).mp a)⟩

abbrev LiveSet (Q : Type) := {S : Set Q // S.Nonempty}

def liveTable (T : Tab Q) : Tab (LiveSet Q) :=
  fun b S U => subsets T b S.val = U.val

theorem live_partial (T : Tab Q) : PartialTable (liveTable T) :=
  fun _ _ _ _ h g => Subtype.ext (h.symm.trans g)

theorem live_path (T : Tab Q) (w : Word) (S U : LiveSet Q) :
    Path (liveTable T) w S U ↔ run (subsets T) w S.val = U.val := by
  induction w generalizing S with
  | nil => exact Subtype.ext_iff
  | cons b w ih =>
    rw [Path,run_cons]
    constructor
    · rintro ⟨Z,h,g⟩
      change subsets T b S.val = Z.val at h
      rw [h]
      exact (ih Z).mp g
    · intro he
      obtain ⟨j,m⟩ := U.property
      rw [← he] at m
      obtain ⟨i,r,_⟩ := (subsets_path _ _ _ _).mp m
      exact ⟨⟨subsets T b S.val,⟨i,r⟩⟩,rfl,(ih _).mpr he⟩

def partialSubsets (A : ReversalCore.NFA Q) : ReversalCore.NFA (LiveSet Q) :=
  ⟨⟨{A.start},Set.singleton_nonempty _⟩,
    fun S => ∃ j, A.final j ∧ j ∈ S.val, liveTable A.table⟩

theorem partialSubsets_accept (A : ReversalCore.NFA Q) (w : Word) :
    (partialSubsets A).accepts w ↔ A.accepts w := by
  let S := (partialSubsets A).start
  have reach (j : Q) :
      run (subsets A.table) w S.val j ↔ Path A.table w A.start j := by
    rw [subsets_path]
    change (∃ x, x = A.start ∧ Path A.table w x j) ↔ _
    simp
  constructor
  · rintro ⟨U,⟨j,f,m⟩,r⟩
    have e := (live_path A.table w S U).mp r
    exact ⟨j,f,(reach j).mp (by rw [e]; exact m)⟩
  · rintro ⟨j,f,r⟩
    have m := (reach j).mpr r
    let U : LiveSet Q := ⟨run (subsets A.table) w S.val,⟨j,m⟩⟩
    exact ⟨U,⟨j,f,m⟩,(live_path A.table w S U).mpr rfl⟩

theorem live_card [Fintype Q] : Fintype.card (LiveSet Q) ≤ 2^Fintype.card Q - 1 := by
  have h : Fintype.card (LiveSet Q) < Fintype.card (Set Q) :=
    Fintype.card_subtype_lt (x := (∅ : Set Q)) (by simp)
  rw [Fintype.card_set] at h
  omega

theorem partial_determinization (h : NAtMost n u v) : PAtMost (2^n-1) u v := by
  obtain ⟨q,le,A,hu,hv⟩ := h
  have sep : (partialSubsets A).separates u v :=
    ⟨(partialSubsets_accept A _).mpr hu,fun r => hv ((partialSubsets_accept A _).mp r)⟩
  obtain ⟨m,l,B,pol,diff⟩ := partial_bound _ (live_partial A.table) sep
  refine ⟨m,l.trans (live_card.trans ?_),B,pol,diff⟩
  rw [Fintype.card_fin]
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) le) _

theorem p_bound (h : u ≠ v) : p u v ≤ 2^d u v - 1 :=
  p_le (partial_determinization (d_spec h).1)

theorem PolyLE.lt (h : PolyLE n u v) (ne : u ≠ v) : n < p u v :=
  h.lower (p_spec ne)

theorem PolyEq.lt_min (h : PolyEq n u v) (ne : u ≠ v) : n < min (p u v) (p v u) :=
  _root_.lt_min (h.1.lt ne) (h.2.lt ne.symm)

end
end WSA
