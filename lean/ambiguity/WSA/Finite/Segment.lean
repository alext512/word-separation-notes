import WSA.Finite.Rotors
import WSA.Finite.Distinct
import WSA.Finite.Agreement

/-! Combine finite groups of certificates while preserving distinctness of the tested tables. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Sample

/-- All conclusions about an actual mathematical table. The membership relation
of the explicit sample does not retain the computational witnesses. -/
def Valid (w : Word) (S : Subject) :=
  S.1 ≤ 14 ∧ Strong S.2 ∧ EU S.2 ∧ RotorClass S.2 3 ∧ Paper.OnRows S.2 w ∧
  val S.2 (frontWord w longShort) = val S.2 (frontWord w shortLong)

def alive (S : Subject) : Bool := decide (CompletePaths S.2)

def licensed (l : List ℕ) (D : Test) :=
  decide (D.n ≤ 14) && D.connected && D.rotation && D.check l

theorem licensed_ok {D : Test} {l : List ℕ} (a : licensed l D = true) :
    Valid (word l) D.subject ∧ alive D.subject = D.live := by
  simp only [licensed,Bool.and_eq_true,decide_eq_true_eq] at a
  obtain ⟨⟨⟨n,s⟩,r⟩,g⟩ := a
  have t := Test.checked g
  refine ⟨⟨n,Test.strong t.size s,t.eu,Test.rotor t.size r,t.rows,
    coded (by rwa [Fintype.card_fin]) t.det t.eu⟩,?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [alive,decide_eq_true_eq,t.live]
  rfl

structure Segment (l : List ℕ) (L : List Subject) (lo hi n k : ℕ) : Prop where
  size : L.length = n
  count : (L.filter alive).length = k
  distinct : Distinct L lo hi
  valid : ∀ S ∈ L, Valid (word l) S

def checkedList (l : List ℕ) (L : List Test) (lo hi n k : ℕ) :=
  (L.length == n) && ((L.filter Test.live).length == k) &&
    increasing L lo hi && L.all (licensed l)

theorem certify {l : List ℕ} {L : List Test} {lo hi n k : ℕ}
    (a : checkedList l L lo hi n k = true) :
    Segment l (L.map Test.subject) lo hi n k := by
  simp only [checkedList,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at a
  obtain ⟨⟨⟨s,t⟩,i⟩,h⟩ := a
  refine ⟨(List.length_map _).trans s,?_,distinct i,?_⟩
  · rw [List.filter_map,List.length_map,← t]
    apply congrArg List.length
    exact List.filter_congr fun d m => (licensed_ok (h d m)).2
  · intro S m
    obtain ⟨D,e,rfl⟩ := List.mem_map.mp m
    exact (licensed_ok (h D e)).1

theorem Segment.cat {l : List ℕ} {X Y : List Subject} {lo mid hi m n k j : ℕ}
    (a : Segment l X lo mid m k) (b : Segment l Y mid hi n j) :
    Segment l (X++Y) lo hi (m+n) (k+j) := by
  refine ⟨by rw [List.length_append,a.size,b.size],
    by rw [List.filter_append,List.length_append,a.count,b.count],a.distinct.cat b.distinct,?_⟩
  intro S s
  exact (List.mem_append.mp s).elim (a.valid S) (b.valid S)

end Sample

end
end WSA
