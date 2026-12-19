import Gap.Probe

/-! The precise side read by a child counter. Occurrences start at one. -/
namespace WordSeparation.Gap.Probe
open GapCore

variable {A : Type} [DecidableEq A] {a b : A} {w : List A} {p : Probe A}
    {n k i : Nat}

theorem head_count (a b : A) (w : List A) :
    freq (b::w) a = unitAt a b + freq w a := total_cons _ _ _

theorem at_cut (l r : List A) (a : A) :
    freq (l++a::r) a = freq l a + (1 + freq r a) := by
  rw [freq,total_append,← freq,← freq,head_count]
  simp [unitAt]

theorem occurrence (h : i < freq w a) :
    ∃ l r, w = l ++ a::r ∧ freq l a = i := by
  induction w generalizing i with
  | nil => simp [freq] at h
  | cons b w ih =>
    rw [head_count] at h
    by_cases same : a=b
    · subst b
      cases i with
      | zero => exact ⟨[],w,rfl,rfl⟩
      | succ i =>
        rw [show unitAt a a = 1 by simp [unitAt]] at h
        obtain ⟨l,r,eq,v⟩ := ih (i:=i) (by omega)
        exact ⟨a::l,r,by rw [eq]; rfl,by rw [head_count,v]; simp [unitAt,Nat.add_comm]⟩
    rw [show unitAt a b = 0 by simp [unitAt,same],Nat.zero_add] at h
    obtain ⟨l,r,eq,v⟩ := ih h
    exact ⟨b::l,r,by rw [eq]; rfl,by rw [head_count,v]; simp [unitAt,same]⟩

theorem late (a : A) (side : Bool) (w : List A) (h : k ≤ n) :
    feed ⟨a,k,side⟩ n w = if side then w else [] := by
  induction w generalizing n with
  | nil => simp [feed]
  | cons b w ih =>
    have t : k ≤ inc ⟨a,k,side⟩ b n := Nat.le_trans h (Nat.le_add_right _ _)
    have v := Nat.not_lt_of_le t
    cases side <;> simp [feed,sends,ih t,h,v]

theorem split_read (l r : List A) (a : A) (side : Bool)
    (h : k = n + freq l a + 1) :
    feed ⟨a,k,side⟩ n (l ++ a::r) = if side then r else l := by
  induction l generalizing n with
  | nil =>
    have eq : k = n+1 := by simpa [freq] using h
    have j : inc ⟨a,k,side⟩ a n = k := by simp [inc,unitAt,eq]
    have v : ¬ k ≤ n := by omega
    cases side <;> simp [feed,sends,j,late,v]
  | cons b l ih =>
    rw [head_count] at h
    have eq : k = inc ⟨a,k,side⟩ b n + freq l a + 1 := by
      change k = n + unitAt a b + freq l a + 1
      omega
    have v : inc ⟨a,k,side⟩ b n < k := by omega
    have u : ¬ k ≤ n := by omega
    cases side <;> simp [feed,sends,ih eq,v,u]

theorem probe_at (l r : List A) (a : A) (side : Bool) (p : Probe A)
    (h : k = freq l a + 1) :
    output (⟨a,k,side⟩::p) (l++a::r) =
      freq (l++a::r) a :: output p (if side then r else l) := by
  rw [cons_output,split_read l r a side (by omega : k = 0 + freq l a + 1)]

theorem nil_output (w : List A) : output [] w = [] := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

theorem count_output (w : List A) (a : A) :
    output [⟨a,0,false⟩] w = [freq w a] := by
  rw [cons_output,nil_output]

end WordSeparation.Gap.Probe
