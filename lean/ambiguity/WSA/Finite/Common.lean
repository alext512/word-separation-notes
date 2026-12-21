import WSA.Finite.Family
import WSA.Finite.Coverage
import WSA.Finite.Last
import WSA.Finite.Draw

/-! The finite common-word example, including the first successful prefix and the coded pair. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Sample

open Finset Matrix Cycles

def commonWord := word exponents

def complete := subjects.filter (fun S => decide (∀ u, val S.2 u ≠ 0))

def killed := subjects.filter (fun S => decide (val S.2 commonWord = 0))

theorem complete_eq : complete = subjects.filter alive := by
  apply List.filter_congr
  intro S _
  apply Bool.eq_iff_iff.mpr
  rw [alive,decide_eq_true_eq,decide_eq_true_eq,Paper.nonzero_products]

theorem killed_eq : killed = subjects.filter (fun S => !alive S) := by
  apply List.filter_congr
  intro S h
  have v := subjects_ok.valid _ h
  have g : Paper.OnRows S.2 commonWord := v.2.2.2.2.1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,← g.1,Bool.not_eq_true',alive,decide_eq_false_iff_not,
    Paper.nonzero_products]
  simp

theorem counts : subjects.Nodup ∧ subjects.length = 1101 ∧ complete.length = 730 ∧
    killed.length = 371 := by
  have z := subjects_ok
  have t := List.length_eq_length_filter_add (l := subjects) alive
  rw [complete_eq,killed_eq]
  rw [z.count,z.size] at t
  exact ⟨z.distinct.2.1,z.size,z.count,by omega⟩

theorem all_tables (S : Subject) (h : S ∈ subjects) :
    S.1 ≤ 14 ∧ Strong S.2 ∧ EU S.2 ∧ RotorClass S.2 3 ∧ Paper.OnRows S.2 commonWord ∧
    val S.2 (frontWord commonWord longShort) = val S.2 (frontWord commonWord shortLong) :=
  subjects_ok.valid S h

theorem material (S : Subject) (h : S ∈ complete) :
    ∃ (P : Perm (Fin S.1)) (i : Fin S.1) (r : Col (Fin S.1)),
      Spins S.2 P ∧ PrimeCycles P 3 ∧
      r = (denominator P : ℚ) • (1-Mean.step S.2 P).adjugateᵀ i ∧
      Mean.Sharp S.2 P 14 3 r ∧ ∀ j, Settled S.2 r j commonWord := by
  rw [complete_eq,List.mem_filter,alive,decide_eq_true_eq] at h
  exact (subjects_ok.valid _ h.1).weight h.2

theorem empty_products (S : Subject) (h : S ∈ killed) : val S.2 commonWord = 0 :=
  of_decide_eq_true (List.mem_filter.mp h).2

theorem at_step (k : ℕ) :
    (∀ S ∈ subjects, Paper.OnRows S.2 (word (exponents.take k))) ↔ 78 ≤ k := by
  constructor
  · intro h
    by_contra! a
    have m : finish.subject ∈ subjects := List.mem_append_right _ finish_mem
    exact first k a ((det_iff (subjects_ok.valid _ m).2.2.1).mpr (h _ m))
  · intro h S m
    rw [List.take_of_length_le (published.1.trans_le h)]
    exact (subjects_ok.valid _ m).2.2.2.2.1

theorem common :
    subjects.Nodup ∧ subjects.length = 1101 ∧ complete.length = 730 ∧ killed.length = 371 ∧
    exponents.length = 78 ∧ commonWord.length = 742147 ∧
    (trials (Mean.law 14) 78).Gets commonWord ∧
    (frontWord commonWord longShort).length = 267460491275 ∧
    (frontWord commonWord shortLong).length = 267460491275 ∧
    frontWord commonWord longShort ≠ frontWord commonWord shortLong ∧
    (∀ k, (∀ S ∈ subjects, Paper.OnRows S.2 (word (exponents.take k))) ↔ 78 ≤ k) ∧
    (∀ S ∈ subjects, Valid commonWord S) := by
  obtain ⟨a,b,c,d⟩ := counts
  obtain ⟨m,n,t⟩ := published
  obtain ⟨x,y,z⟩ := coded_lengths n
  exact ⟨a,b,c,d,m,n,t,x,y,z,at_step,subjects_ok.valid⟩

end Sample

end
end WSA
