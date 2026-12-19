import Gap.Records
import Gap.Marker
import Mathlib.Data.List.Sort

/-! The special report at zero and the ends of all real occurrences. -/
namespace WordSeparation.Gap
open GapCore GapCore.Overlap
open scoped Classical
noncomputable section

variable {w x y : Bits} {k i j N : ℕ}

def times (w x : Bits) : List ℕ :=
  GapCore.select (List.range (x.length+1)) (fun t => t=0 ∨ Occurs w x t)

theorem mem_times : i ∈ times w x ↔ i = 0 ∨ Occurs w x i := by
  rw [times,select_mem,List.mem_range]
  refine ⟨And.right,fun p => ⟨?_,p⟩⟩
  rcases p with eq|h
  · omega
  exact Nat.lt_succ_of_le h.2.1

theorem times_bound (w x : Bits) : (times w x).length ≤ x.length+1 := by
  simpa only [List.length_range] using
    select_le (List.range (x.length+1)) (fun t => t=0 ∨ Occurs w x t)

theorem times_zero (w x : Bits) : (times w x)[0]? = some 0 := by
  rw [times,List.range_succ_eq_map,select_cons,if_pos (Or.inl rfl)]
  rfl

theorem times_pos (w x : Bits) : 0 < (times w x).length :=
  List.length_pos_iff.mpr (by intro eq; have h := times_zero w x; rw [eq] at h; contradiction)

theorem times_sorted (w x : Bits) : (times w x).Sorted (· < ·) :=
  (List.sorted_lt_range _).filter _

theorem unchanged (u : Bool) (t : i ≤ x.length) : Occurs w (x++[u]) i ↔ Occurs w x i := by
  have g (a : w.length ≤ i) (j : ℕ) (h : j < w.length) :
      (x++[u])[i-w.length+j]? = x[i-w.length+j]? := List.getElem?_append_left (by omega)
  constructor
  · rintro ⟨a,_,f⟩
    exact ⟨a,t,fun j h => (f j h).trans (g a j h)⟩
  rintro ⟨a,_,f⟩
  exact ⟨a,by simp; omega,fun j h => (f j h).trans (g a j h).symm⟩

theorem times_snoc (w x : Bits) (u : Bool) :
    times w (x++[u]) = times w x ++
      if Occurs w (x++[u]) (x.length+1) then [x.length+1] else [] := by
  rw [times,times,List.length_append,List.length_singleton,List.range_succ]
  unfold GapCore.select
  rw [List.filter_append]
  congr 1
  · apply List.filter_congr
    intro i hi
    have d := Nat.le_of_lt_succ (List.mem_range.mp hi)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,unchanged u d]
  by_cases h : Occurs w (x++[u]) (x.length+1) <;> simp [h]

theorem times_distinct (pk : 0 < k) (p : Marked w x y k) : times w x ≠ times w y := by
  obtain ⟨l,_,i,ox,oy⟩ := p
  intro eq
  have t := ox.1
  have m : i ∈ times w y := eq ▸ mem_times.mpr (.inr ox)
  exact oy ((mem_times.mp m).resolve_left (by omega))

def whenAt (w x : Bits) (i : ℕ) := ((times w x)[i]?).getD 0

theorem value (h : i < (times w x).length) : whenAt w x i = (times w x)[i] := by
  simp [whenAt,List.getElem?_eq_getElem h]

theorem when_mem (h : i < (times w x).length) : whenAt w x i ∈ times w x := by
  rw [value h]
  exact List.getElem_mem _

theorem when_bound (h : i < (times w x).length) : whenAt w x i ≤ x.length := by
  rcases mem_times.mp (when_mem h) with e|o
  · omega
  exact o.2.1

theorem when_spacing (l : w.length = 2*k) (no : ¬ShortPeriod w k)
    (lt : i < j) (h : j < (times w x).length) :
    whenAt w x i + k ≤ whenAt w x j := by
  have low : i < (times w x).length := by omega
  have g : whenAt w x i < whenAt w x j := by
    rw [value low,value h]
    exact (times_sorted _ _).rel_get_of_lt (a:=⟨i,low⟩) (b:=⟨j,h⟩) lt
  have a := (mem_times.mp (when_mem h)).resolve_left (by omega)
  rcases mem_times.mp (when_mem low) with eq|b
  · have := a.1
    omega
  exact spaced_ends no b a g

theorem realize (l : w.length = 2*k) (no : ¬ShortPeriod w k)
    (sz : (times w x).length = N+1) :
    ∃ X : Stream N k, X.time N ≤ x.length ∧ record X = times w x := by
  let X : Stream N k :=
    ⟨whenAt w x,by simp [whenAt,times_zero],fun _ lt =>
        when_spacing l no (Nat.lt_succ_self _) (by omega)⟩
  refine ⟨X,when_bound (by omega),?_⟩
  apply List.ext_getElem?
  intro i
  by_cases a : i ≤ N
  · rw [record_get _ a]
    change some (whenAt w x i) = _
    rw [value (by omega),List.getElem?_eq_getElem (by omega)]
  rw [List.getElem?_eq_none (by rw [record,stamps_length]; omega),
      List.getElem?_eq_none (by omega)]

end
end WordSeparation.Gap
