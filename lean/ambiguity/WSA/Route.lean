import WSA.Shorten
import WSA.Invisible

/-! Composition and uniform short spellings for a list of prescribed cuts. -/
namespace WSA
open ReversalCore
open scoped Classical
noncomputable section

variable {N : Tab ℕ} {S R U : Set ℕ} {q k s m : ℕ} {u v w : Word}

/-- A tight route restores all protected sites. -/
def Route (N : Tab ℕ) (k : ℕ) (S R : Set ℕ) :=
  ∃ w, Pins N k w ∧ Tight N w S R

/-- A route without any requirement on paths starting outside the input. -/
def Move (N : Tab ℕ) (k : ℕ) (S R : Set ℕ) :=
  ∃ w, Pins N k w ∧ after N w S = R

theorem Route.refl (N : Tab ℕ) (k : ℕ) (S : Set ℕ) : Route N k S S :=
  ⟨[],Pins.nil _ _,Tight.nil _ _⟩

theorem Route.move (h : Route N k S R) : Move N k S R := by
  obtain ⟨w,p,g⟩ := h
  exact ⟨w,p,g.out⟩

theorem Route.trans (h : Route N k S R) (g : Route N k R U) : Route N k S U := by
  obtain ⟨w,p,a⟩ := h
  obtain ⟨v,q,b⟩ := g
  exact ⟨w++v,p.cat q,a.cat b⟩

theorem Move.trans (h : Move N k S R) (g : Move N k R U) : Move N k S U := by
  obtain ⟨w,p,a⟩ := h
  obtain ⟨v,q,b⟩ := g
  exact ⟨w++v,p.cat q,by rw [after_append,a,b]⟩

def work (k : ℕ) : Set ℕ := {i | i < k}

/-- On working inputs the word is exactly the partial constant to s defined
on the complement of S. -/
structure Finish (N : Tab ℕ) (k s : ℕ) (S : Set ℕ) (w : Word) : Prop where
  pins : Pins N k w
  row : ∀ i < k, ∀ j, Path N w i j ↔ i ∉ S ∧ j = s

theorem Finish.cat (p : Pins N k u) (a : Tight N u S R) (f : Finish N k s R v) :
    Finish N k s S (u++v) := by
  refine ⟨p.cat f.pins,?_⟩
  intro i hi j
  rw [path_append]
  constructor
  · rintro ⟨z,e,h⟩
    obtain ⟨nz,rfl⟩ := (f.row z (p.inside hi e) j).mp h
    exact ⟨fun m => nz (a.out ▸ (show z ∈ after N u S from ⟨i,m,e⟩)),rfl⟩
  · rintro ⟨m,rfl⟩
    obtain ⟨z,nz,e⟩ := a.survives _ m
    exact ⟨z,e,(f.row z (p.inside hi e) _).mpr ⟨nz,rfl⟩⟩

theorem Finish.shorten (f : Finish N k s S w) (c : ClosedAt N q) (size : q ≤ k+2) :
    ∃ v, v.length ≤ stepCost q ∧ Finish N k s S v := by
  obtain ⟨v,len,p,a,_,b,_⟩ := shorten_pinned c size f.pins (work k) ∅ {s} ∅
  refine ⟨v,len,p,?_⟩
  intro i hi j
  have e : Path N v i s ↔ i ∉ S := by
    have z := Set.ext_iff.mp b i
    simpa only [back,Set.mem_setOf,Set.mem_singleton_iff,exists_eq_left,
      f.row i hi,and_true] using z
  constructor
  · intro t
    have h : j ∈ after N v (work k) := ⟨i,hi,t⟩
    rw [a] at h
    obtain ⟨y,hy,r⟩ := h
    have js := ((f.row _ hy _).mp r).2
    exact ⟨e.mp (js ▸ t),js⟩
  · rintro ⟨m,rfl⟩
    exact e.mpr m

theorem Finish.kill (f : Finish N k s S w) (h : S ⊆ work k)
    (a : endsAt N u s = S) : Dead N (u++w) s := by
  rw [dead_iff]
  intro j
  rw [path_append]
  rintro ⟨i,e,p⟩
  have m : i ∈ S := a ▸ (show i ∈ endsAt N u s from e)
  exact ((f.row i (h m) _).mp p).1 m

theorem Finish.restore (f : Finish N k s R w) (h : S ⊆ work k)
    (a : endsAt N u s = S) (diff : ¬ S ⊆ R) : Single N (u++w) s s := by
  rw [single_iff]
  intro j
  rw [path_append]
  constructor
  · rintro ⟨i,e,p⟩
    have m : i ∈ S := a ▸ (show i ∈ endsAt N u s from e)
    exact ((f.row i (h m) _).mp p).2
  · intro ej
    subst j
    obtain ⟨i,m,n⟩ := Set.not_subset.mp diff
    have p : i ∈ endsAt N u s := by rwa [a]
    exact ⟨i,p,(f.row i (h m) _).mpr ⟨n,rfl⟩⟩

def OrderedCuts {B : Word} (C : Cuts B m) : Prop :=
  ∀ i j, i < j → ∀ b, (C.pre i).count b ≤ (C.pre j).count b

def Cuts.push {B : Word} (C : Cuts B m) (u : Word) : Cuts (u ++ B) (m+1) where
  pre := Fin.cases u fun i => u ++ C.pre i
  post := Fin.cases B C.post
  split := by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simp [List.append_assoc,C.split]

theorem OrderedCuts.push {B : Word} {C : Cuts B m} (h : OrderedCuts C) (u : Word) :
    OrderedCuts (C.push u) := by
  intro i j lt b
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact le_rfl
    | succ j => simp [Cuts.push]
  | succ i =>
    cases j using Fin.cases with
    | zero => exact False.elim (Fin.not_lt_zero _ lt)
    | succ j =>
      simpa only [Cuts.push,Fin.cases_succ,List.count_append] using
        Nat.add_le_add_left (h i j (Fin.succ_lt_succ_iff.mp lt) b) (u.count b)

/-- Build a tour from a preceding set S. Its suffix at each cut is already
a partial constant on the complement of the set at that cut. -/
theorem tour (c : ClosedAt N q) (size : q ≤ k+2) (X : Fin m → Set ℕ)
    (start : ∀ i, Route N k S (X i))
    (step : ∀ i j, i < j → Route N k (X i) (X j))
    (last : ∃ w, Finish N k s S w)
    (exit : ∀ i, ∃ w, Finish N k s (X i) w) :
    ∃ (B : Word) (C : Cuts B m), B.length ≤ (m+1)*stepCost q ∧
      Finish N k s S B ∧ OrderedCuts C ∧
      ∀ i, Pins N k (C.pre i) ∧ Tight N (C.pre i) S (X i) ∧ Finish N k s (X i) (C.post i) := by
  induction m generalizing S with
  | zero =>
    obtain ⟨w,h⟩ := last
    obtain ⟨v,l,f⟩ := h.shorten c size
    let C : Cuts v 0 := ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i⟩
    exact ⟨v,C,by simpa using l,f,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨w,p,h⟩ := start 0
    obtain ⟨u,lu,pu,t⟩ := short_tight c size p h
    obtain ⟨B,C,l,f,o,a⟩ := ih (S := X 0) (fun i => X i.succ)
      (fun i => step 0 i.succ (Fin.succ_pos _))
      (fun i j e => step _ _ (Fin.succ_lt_succ_iff.mpr e))
      (exit 0) (fun i => exit i.succ)
    refine ⟨_,C.push u,?_,Finish.cat pu t f,o.push _,?_⟩
    · rw [List.length_append,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add l lu
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨pu,t,f⟩
      | succ i =>
        obtain ⟨b,e,g⟩ := a i
        exact ⟨pu.cat b,t.cat e,g⟩

end
end WSA
