import Gap.Grant

/-! A logarithmic-budget probe separates the reference descriptor word
from any other word, with no bound on that other word. -/
namespace WordSeparation.Gap.Probe
open GapCore

variable {A : Type} [DecidableEq A] {P : Reports A} {l r b j : Nat}
    {V Z : List A}

def Detect (V Z : List A) (b : Nat) :=
  ∃ p : Probe A, ok V b p ∧ output p V ≠ output p Z

theorem by_count (a : A) (ne : freq V a ≠ freq Z a) (le : freq V a ≤ b) :
    Detect V Z b := by
  refine ⟨[⟨a,0,false⟩],⟨by simp,?_⟩,?_⟩
  · rw [count_output,List.sum_cons,List.sum_nil,Nat.add_zero]
    exact le
  rw [count_output,count_output]
  exact fun e => ne (List.cons.inj e).1

theorem from_side {x y u v : List A} {a : A} (side : Bool)
    (same : freq u a = freq x a) (le : freq (x++a::y) a ≤ b)
    (h : Detect (if side then y else x) (if side then v else u) (b-freq (x++a::y) a)) :
    Detect (x++a::y) (u++a::v) b := by
  obtain ⟨p,⟨len,wt⟩,ne⟩ := h
  let g : Gate A := ⟨a,freq x a + 1,side⟩
  have one : output (g::p) (x++a::y) =
      freq (x++a::y) a :: output p (if side then y else x) := probe_at _ _ _ _ _ rfl
  have two : output (g::p) (u++a::v) =
      freq (u++a::v) a :: output p (if side then v else u) :=
    probe_at _ _ _ _ _ (by rw [same])
  have pos : 0 < freq (x++a::y) a := by rw [at_cut]; omega
  refine ⟨g::p,⟨?_,?_⟩,?_⟩
  · rw [List.length_cons]
    omega
  · rw [one,List.sum_cons]
    omega
  rw [one,two]
  exact fun e => ne (List.cons.inj e).2

theorem detect (g : Grant P l r b) (le : l ≤ r) (ne : Z ≠ word P.desc l r) :
    Detect (word P.desc l r) Z b := by
  induction b using Nat.strongRecOn generalizing l r Z with
  | ind b ih =>
    rcases Nat.eq_or_lt_of_le le with eq|lt
    · subst r
      have empty : word P.desc l l = [] := by simp [word,slots]
      rw [empty] at ne ⊢
      cases Z with
      | nil => contradiction
      | cons a xs =>
        apply by_count a
        · rw [head_count]
          simp [freq,unitAt]
          omega
        simp [freq]
    obtain ⟨j,lo,hi,p,cap,left,right⟩ := pivot P lt g
    let x := word P.desc l j
    let y := word P.desc (j+1) r
    let a := P.desc j
    have split : word P.desc l r = x++a::y := word_split _ lo hi
    have cost : P.multiplicity ⟨l,r,j⟩ = freq (x++a::y) a := by
      change freq (word P.desc l r) a = _
      rw [split]
    have smaller : b-P.multiplicity ⟨l,r,j⟩ < b := by omega
    rw [split] at ne ⊢
    rw [cost] at cap
    by_cases h : freq (x++a::y) a = freq Z a
    · have hpos : freq x a < freq Z a := by rw [← h,at_cut]; omega
      obtain ⟨u,v,rfl,same⟩ := occurrence hpos
      by_cases eq : u=x
      · subst u
        have no : v ≠ y := by intro e; exact ne (by rw [e])
        apply from_side true same cap
        rw [← cost]
        exact ih _ smaller right hi no
      apply from_side false same cap
      rw [← cost]
      exact ih _ smaller left lo eq
    exact by_count a h cap

theorem distinguishes {e U : Nat} (scale : Scale P.m U) (len : P.m < 2^e)
    (cuts : P.boundaries ≤ e) (score : P.chi U ≤ e*U) :
    (machine A).Distinguishable (ok (word P.desc 0 P.m) (100*e)) (word P.desc 0 P.m) := by
  intro Z ne
  obtain ⟨p,h,no⟩ := detect (grant_root scale len cuts score) (Nat.zero_le _) ne
  refine ⟨p,h,?_⟩
  unfold Probes.Separates
  rw [evaluated,evaluated]
  exact no

end WordSeparation.Gap.Probe
