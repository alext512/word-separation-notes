import Gap.Population
import Gap.Count

/-! Process the special time zero once, then read one bit at a time.
The tracked token's state is independent of every other token. -/
namespace WordSeparation.Gap.Scheme
open GapCore
open scoped Classical
noncomputable section

variable (M : Scheme)

def message (w x : Bits) := Match.signal w M.p M.S.alphabet x

def history (w x : Bits) : Cell → Token :=
  List.reverseRecOn (motive:=fun _ => Cell → Token) x
    (fun i => M.play (M.filtered (lab M.p 0)) (seed i))
    (fun z b F i => M.play (M.message w (z++[b])) (F i))

theorem history_start (w : Bits) :
    M.history w [] = fun i => M.play (M.filtered (lab M.p 0)) (seed i) := by
  rw [history,List.reverseRecOn_nil]

theorem history_add (w x : Bits) (b : Bool) :
    M.history w (x++[b]) = fun i => M.play (M.message w (x++[b])) (M.history w x i) := by
  rw [history,List.reverseRecOn_concat]
  rfl

theorem bit_event (w x : Bits) (b : Bool) :
    M.event (x.length+1) (times w x) (times w (x++[b])) (M.message w (x++[b])) := by
  constructor
  · intro i hi
    rcases mem_times.mp hi with a|o
    · omega
    exact Nat.lt_succ_of_le o.2.1
  by_cases a : Occurs w (x++[b]) (x.length+1)
  · right
    simp [times_snoc,a,message,Match.signal,filtered]
  left
  simp [times_snoc,a,message,Match.signal]

theorem accurate (w x : Bits) :
    M.Exact x.length (times w x) (M.history w x) := by
  induction x using List.reverseRecOn with
  | nil =>
    rw [M.history_start]
    have first : M.event 0 [] (times w []) (M.filtered (lab M.p 0)) := by
      refine ⟨by simp,.inr ⟨?_,rfl⟩⟩
      simp [times,GapCore.select,List.range_succ]
    exact M.exact_step first M.initial
  | append_singleton x b ih =>
    rw [M.history_add,List.length_append,List.length_singleton]
    exact M.exact_step (M.bit_event w x b) (by rwa [Nat.add_sub_cancel])

theorem overlapping (w x : Bits) :
    total M.cells (fun i => (M.history w x i).score) = tally (times w x) M.accept :=
  (M.accurate w x).sum

end
end WordSeparation.Gap.Scheme
