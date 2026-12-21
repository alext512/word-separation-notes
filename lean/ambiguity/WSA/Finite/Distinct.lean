import WSA.Finite.Evaluate

/-! Ensure that sample counts refer to distinct mathematical tables. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Sample

/-- Equality of these labelled tables identifies the size and both relations. -/
abbrev Subject := Σ n : ℕ, Tab (Fin n)

def Test.subject (D : Test) : Subject := ⟨D.n,D.table⟩

def vector (n : ℕ) (f : ℕ → ℕ → Bool) :=
  (List.range n).flatMap fun i => (List.range n).map (f i)

def serial (n : ℕ) (f : Bool → ℕ → ℕ → Bool) :=
  (vector n (f false) ++ vector n (f true)).foldr (fun b t => 2*t + b.toNat) 1

def index (S : Subject) :=
  serial S.1 fun b i j =>
    if h : i < S.1 then
      if k : j < S.1 then decide (S.2 b ⟨i,h⟩ ⟨j,k⟩) else false
    else false

def Test.index (D : Test) :=
  serial D.n fun b i j => (atRow (D.letter b) i).testBit j

theorem Test.same (D : Test) : Test.index D = Sample.index D.subject := by
  let f (b : Bool) (i j : ℕ) := (atRow (D.letter b) i).testBit j
  let g (b : Bool) (i j : ℕ) :=
    if h : i < D.n then
      if k : j < D.n then decide (D.table b ⟨i,h⟩ ⟨j,k⟩) else false
    else false
  have t (b : Bool) : vector D.n (f b) = vector D.n (g b) := by
    refine List.flatMap_congr fun i hi => List.map_congr_left fun j hj => ?_
    simp only [f,g,dif_pos (List.mem_range.mp hi),dif_pos (List.mem_range.mp hj),Test.table,
      bit,decide_eq_true_eq]
    simp
  change serial D.n f = serial D.n g
  simp only [serial,t]

def increasing : List Test → ℕ → ℕ → Bool
  | [], lo, hi => decide (lo ≤ hi)
  | D :: L, lo, hi => decide (lo < D.index) && increasing L D.index hi

def Distinct (L : List Subject) (lo hi : ℕ) : Prop :=
  lo ≤ hi ∧ L.Nodup ∧ ∀ S ∈ L, lo < index S ∧ index S ≤ hi

theorem distinct {L : List Test} {lo hi : ℕ} (a : increasing L lo hi = true) :
    Distinct (L.map Test.subject) lo hi := by
  induction L generalizing lo with
  | nil => simpa [Distinct,increasing] using a
  | cons D L ih =>
    rw [increasing,Bool.and_eq_true,decide_eq_true_eq,Test.same] at a
    have t := ih (lo := index D.subject) a.2
    rw [List.map_cons]
    refine ⟨a.1.le.trans t.1,List.nodup_cons.mpr ⟨fun m => ?_,t.2.1⟩,?_⟩
    · exact lt_irrefl _ (t.2.2 _ m).1
    · intro S m
      rcases List.mem_cons.mp m with rfl|u
      · exact ⟨a.1,t.1⟩
      · exact ⟨a.1.trans (t.2.2 _ u).1,(t.2.2 _ u).2⟩

theorem Distinct.cat {X Y : List Subject} {lo hi mid : ℕ} (a : Distinct X lo mid)
    (b : Distinct Y mid hi) : Distinct (X++Y) lo hi := by
  refine ⟨a.1.trans b.1,List.nodup_append.mpr ⟨a.2.1,b.2.1,?_⟩,?_⟩
  · intro S x y
    exact not_le_of_gt (b.2.2 _ y).1 (a.2.2 _ x).2
  · intro S m
    rcases List.mem_append.mp m with x|y
    · exact ⟨(a.2.2 _ x).1,(a.2.2 _ x).2.trans b.1⟩
    · exact ⟨a.1.trans_lt (b.2.2 _ y).1,(b.2.2 _ y).2⟩

end Sample

end
end WSA
