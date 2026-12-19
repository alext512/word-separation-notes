import Gap.Slices

/-! Relate indexed streams to actual lists of nonempty report intervals. -/
namespace WordSeparation.Gap
open GapCore GapCore.Probes GapCore.Overlap

variable {N k n m i z s p : Nat} {X Y : Stream N k} {g q : Values}
    {v : List Nat}

def stamp (X : Stream N k) (s : Nat) : Values := fun i => X.time (s+i)
def stamps (X : Stream N k) (s m : Nat) := (List.range (m+1)).map (stamp X s)
def record (X : Stream N k) := stamps X 0 N
def lab (p t : Nat) := if t = 0 then 0 else t%p+1
def time (v : List Nat) := v.headD 0
def check (g q : Values) (i a b : Nat) := (b-a)%q i = g i % q i
def Fits (s m : Nat) (g q : Values) (v : List Nat) :=
  v.length = m+1 ∧ (time v = 0 ↔ s=0) ∧ Tests (listed (List.range m)) (check g q) id v

theorem lab_mod {x y : Nat} (h : lab p x = lab p y) : x%p = y%p := by
  by_cases a : x=0 <;> by_cases b : y=0 <;> simp [lab,a,b] at h ⊢
  exact h

theorem lab_zero (p t : Nat) : lab p t = 0 ↔ t = 0 := by
  unfold lab
  split <;> omega

@[simp] theorem stamps_length (X : Stream N k) (s m : Nat) :
    (stamps X s m).length = m+1 := by simp [stamps]

theorem stamps_get (X : Stream N k) (s : Nat) (h : i ≤ m) :
    (stamps X s m)[i]? = some (X.time (s+i)) := by
  rw [List.getElem?_eq_getElem (by simp; omega)]
  simp [stamps,stamp]

@[simp] theorem time_stamps (X : Stream N k) (s m : Nat) :
    time (stamps X s m) = X.time s := by
  simp [time,stamps,List.range_succ_eq_map,stamp]

theorem record_get (X : Stream N k) (h : i ≤ N) : (record X)[i]? = some (X.time i) := by
  simpa only [Nat.zero_add] using stamps_get X 0 h

theorem bounded (X : Stream N k) (h : X.time N ≤ n) (a : i ≤ N) : X.time i ≤ n :=
  Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (spaced X a (Nat.le_refl _))) h

theorem stamps_shift (X : Stream N k) (h : z+m ≤ N) :
    stamps X z m = ((record X).drop z).take (m+1) := by
  apply List.ext_getElem
  · rw [stamps_length,List.length_take,List.length_drop,record,stamps_length]
    omega
  intro i hi _
  rw [stamps_length] at hi
  simp [record,stamps,stamp,List.getElem_take,List.getElem_drop]

theorem mem_record (X : Stream N k) :
    v ∈ slices (record X) ↔ ∃ z m, z+m ≤ N ∧ v = stamps X z m := by
  rw [mem_slices]
  constructor
  · rintro ⟨n,l,r,eq⟩
    have d := List.length_pos_iff.mpr n
    have f := congrArg List.length eq
    rw [List.length_append,List.length_append,record,stamps_length] at f
    have fit : l.length+(v.length-1) ≤ N := by omega
    refine ⟨_,_,fit,?_⟩
    rw [stamps_shift _ fit,← eq,List.append_assoc,List.drop_left,
      Nat.sub_add_cancel d,List.take_left]
  · rintro ⟨z,m,fit,rfl⟩
    refine ⟨List.ne_nil_of_length_pos (by simp),?_⟩
    rw [stamps_shift _ fit]
    exact ⟨(record X).take z,((record X).drop z).drop (m+1),by
      rw [List.append_assoc,List.take_append_drop,List.take_append_drop]⟩

theorem fits_stamps (pk : 0 < k) (fit : z+m ≤ N) :
    Fits s m g q (stamps X z m) ↔ Passing X s m (modulo g q) z := by
  have special : X.time z = 0 ↔ z = 0 :=
    ⟨fun h => unique_time X pk (by omega) (by omega) (h.trans X.zero.symm),
      fun e => e.symm ▸ X.zero⟩
  rw [Fits,stamps_length,time_stamps,special]
  constructor
  · rintro ⟨_,a,b⟩
    refine ⟨fit,a,fun i hi => ?_⟩
    obtain ⟨x,y,h,j,ok⟩ := b i (List.mem_range.mpr hi)
    simp only [id_eq,stamps_get _ _ (by omega : i ≤ m),
      stamps_get _ _ (by omega : i+1 ≤ m),Option.some.injEq] at h j
    subst x y
    simpa [modulo,window,check,Nat.add_assoc] using ok
  · rintro ⟨_,a,b⟩
    refine ⟨rfl,a,fun i hi => ?_⟩
    have lt := List.mem_range.mp hi
    refine ⟨_,_,stamps_get X z (by omega : i ≤ m),stamps_get X z lt,?_⟩
    simpa [modulo,window,check,Nat.add_assoc] using b i lt

theorem fit_hit (pk : 0 < k) (h : v ∈ slices (record X)) (f : Fits s m g q v) :
    ∃ z, Passing X s m (modulo g q) z ∧ v = stamps X z m := by
  obtain ⟨z,r,fit,rfl⟩ := (mem_record X).mp h
  have eq := f.1
  rw [stamps_length] at eq
  cases Nat.succ.inj eq
  exact ⟨z,(fits_stamps pk fit).mp f,rfl⟩

end WordSeparation.Gap
