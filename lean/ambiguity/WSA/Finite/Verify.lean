import WSA.Finite.Jumps

/-! A common-word certificate checks all continuations and classifies complete tables. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Sample

def both (f : Bool → Bool) : Bool := f false && f true
def every (n : ℕ) (f : ℕ → Bool) : Bool := (List.range n).all f
def anyAt (n : ℕ) (f : ℕ → Bool) : Bool := (List.range n).any f

theorem both_true (f : Bool → Bool) : both f = true ↔ ∀ b, f b = true := by
  rw [both,Bool.and_eq_true]
  exact ⟨fun ⟨a,b⟩ i => by cases i; exact a; exact b,fun h => ⟨h _,h _⟩⟩

theorem every_true (n : ℕ) (f : ℕ → Bool) :
    every n f = true ↔ ∀ i : Fin n, f i.val = true := by
  simp only [every,List.all_eq_true,List.mem_range]
  exact ⟨fun h i => h i i.isLt,fun h i l => h ⟨i,l⟩⟩

theorem any_true (n : ℕ) (f : ℕ → Bool) :
    anyAt n f = true ↔ ∃ i : Fin n, f i.val = true := by
  simp only [anyAt,List.any_eq_true,List.mem_range]
  exact ⟨fun ⟨i,l,t⟩ => ⟨⟨i,l⟩,t⟩,fun ⟨i,t⟩ => ⟨i,i.isLt,t⟩⟩

namespace Test
variable {D : Test} {l : List ℕ}

def closed (D : Test) (L : List ℕ) : Bool :=
  L.all fun s => both fun b => L.contains (image s (D.letter b))

def safe (D : Test) : Bool := both (fun b => (D.letter b).length == D.n) &&
  every D.n (fun i => D.basis.contains (2^i)) &&
  D.closed D.basis &&
  D.basis.all (fun s => both fun b => separate s (D.letter b)) &&
  D.basis.all (fun s => roll s D.p D.order == s)

def live (D : Test) : Bool := anyAt D.n (fun i => D.active.testBit i)

def agrees (D : Test) (l : List ℕ) : Bool := every D.n fun i =>
  let t := D.run (2^i) (l.take D.steps)
  if D.active.testBit i then D.keep.contains t else t == 0

def check (D : Test) (l : List ℕ) : Bool :=
  D.safe && D.closed D.keep &&
  D.keep.all (fun s => anyAt D.n fun i => (s &&& D.active) == 2^i) &&
  D.agrees l

structure Safe (D : Test) : Prop where
  size : D.Sizes
  start : D.Covers
  step : D.Closed D.basis
  apart : D.Unique
  cycle : D.Cycle

theorem closed_iff (D : Test) (L : List ℕ) : D.closed L = true ↔ D.Closed L := by
  simp only [closed,List.all_eq_true,both_true,List.contains_iff_mem,Closed]

theorem safe_iff (D : Test) : D.safe = true ↔ D.Safe := by
  simp only [safe,Bool.and_eq_true,both_true,beq_iff_eq,every_true,List.contains_iff_mem,
    closed_iff,List.all_eq_true]
  exact ⟨fun ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ => ⟨a,b,c,d,e⟩,
    fun ⟨a,b,c,d,e⟩ => ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩⟩

theorem agrees_iff (a : D.Safe) :
    D.agrees l = true ↔ D.Marks (word (l.take D.steps)) := by
  rw [agrees,every_true]
  refine forall_congr' fun i => ?_
  simp only [run_eq a.cycle a.step (a.start i)]
  by_cases g : bit D.active i.val
  · simp [bit] at g
    simp [bit,g]
  · unfold bit at g
    simp [bit,g]

structure Checked (D : Test) (l : List ℕ) : Prop extends Safe D where
  next : D.Closed D.keep
  hits : D.Hits
  mark : D.Marks (word (l.take D.steps))

theorem checked (a : D.check l = true) : D.Checked l := by
  simp only [check,Bool.and_eq_true,safe_iff,closed_iff,List.all_eq_true,any_true,
    beq_iff_eq] at a
  obtain ⟨⟨⟨s,t⟩,g⟩,b⟩ := a
  exact ⟨s,t,g,(agrees_iff s).mp b⟩

theorem Checked.full (h : D.Checked l) : D.Marks (word l) := by
  have t := h.mark.cat h.next (word (l.drop D.steps))
  rwa [word,word,← List.flatMap_append,List.take_append_drop] at t

theorem Checked.eu (h : D.Checked l) : EU D.table := Test.eu h.size h.step h.start h.apart

theorem Checked.det (h : D.Checked l) : DetOn D.table (word l) :=
  h.full.det h.size h.hits h.next

theorem Checked.rows (h : D.Checked l) : Paper.OnRows D.table (word l) :=
  h.full.rows h.size h.hits h.next h.eu

theorem Checked.live (h : D.Checked l) : D.live = true ↔ CompletePaths D.table := by
  rw [Test.live,any_true]
  constructor
  · rintro ⟨i,a⟩
    exact (h.det.lasts i ((h.full.live h.size h.hits i).mpr a)).complete
  · intro c
    obtain ⟨i,u⟩ := c (word l)
    exact ⟨i,(h.full.live h.size h.hits i).mp u⟩

end Test
end Sample

end
end WSA
