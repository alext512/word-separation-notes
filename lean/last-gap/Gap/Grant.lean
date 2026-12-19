import Gap.Rank

/-! An interval can spend the multiplicity of the current pivot, leaving
a valid budget for every chain starting on either side. -/
namespace WordSeparation.Gap.Probe
open GapCore

variable {A : Type} [DecidableEq A] {P : Reports A} {l r b j s t d : Nat}
    {f : Nat → Interval}

structure Track (P : Reports A) (l r d : Nat) (f : Nat → Interval) : Prop where
  start : 0 < d → (f 0).lo = l ∧ (f 0).hi = r
  center : ∀ i, i < d → (f i).Central
  minimum : ∀ i, i < d → P.Minimum (f i)
  next : ∀ i, i+1 < d → (f i).Side (f (i+1))

def Grant (P : Reports A) (l r b : Nat) :=
  ∀ d f, Track P l r d f → span (fun i => P.multiplicity (f i)) 0 d ≤ b

theorem grant_root {e U : Nat} (scale : Scale P.m U) (len : P.m < 2^e)
    (cuts : P.boundaries ≤ e) (score : P.chi U ≤ e*U) : Grant P 0 P.m (100*e) := by
  intro d f path
  have C : Chain P d f := ⟨path.start,path.center,path.minimum,path.next⟩
  have g := logarithmic_chain C scale len cuts score
  omega

def prepend (I : Interval) (f : Nat → Interval) : Nat → Interval
  | 0 => I
  | i+1 => f i

theorem join_cost (P : Reports A) (I : Interval) (f : Nat → Interval) (d : Nat) :
    span (fun i => P.multiplicity (prepend I f i)) 0 (d+1) =
      P.multiplicity I + span (fun i => P.multiplicity (f i)) 0 d := by
  rw [span_split _ (show 0 ≤ 1 by decide) (by omega),span_one,Nat.add_comm d 1,
    ← span_shift]
  rfl

theorem Grant.drop (g : Grant P l r b) (cent : (Interval.mk l r j).Central)
    (small : P.Minimum ⟨l,r,j⟩)
    (side : (s=l ∧ t=j) ∨ (s=j+1 ∧ t=r)) :
    P.multiplicity ⟨l,r,j⟩ ≤ b ∧ Grant P s t (b-P.multiplicity ⟨l,r,j⟩) := by
  let I := Interval.mk l r j
  have le (d f) (h : Track P s t d f) :
      P.multiplicity I + span (fun i => P.multiplicity (f i)) 0 d ≤ b := by
    rw [← join_cost]
    apply g
    refine ⟨fun _ => ⟨rfl,rfl⟩,?_,?_,?_⟩
    · rintro (_|i) hi
      · exact cent
      exact h.center i (by omega)
    · rintro (_|i) hi
      · exact small
      exact h.minimum i (by omega)
    · rintro (_|i) hi
      · obtain ⟨a,c⟩ := h.start (by omega)
        change I.Side (f 0)
        unfold Interval.Side
        rw [a,c]
        exact side
      exact h.next i (by omega)
  constructor
  · have u := le 0 (fun _ => I) ⟨by intros; omega,by intros; omega,by intros; omega,
      by intros; omega⟩
    exact Nat.le_trans (Nat.le_add_right _ _) u
  intro d f h
  have := le d f h
  change _ ≤ b-P.multiplicity I
  omega

omit [DecidableEq A] in
theorem word_split (a : Nat → A) (lo : l ≤ j) (hi : j < r) :
    word a l r = word a l j ++ a j :: word a (j+1) r := by
  have v : slots l (j+1) ++ slots (j+1) r = slots l r := by
    unfold slots
    have e := List.range'_append (m:=j+1-l) (n:=r-(j+1)) (s:=l) (step:=1)
    rw [Nat.one_mul,Nat.add_sub_of_le (by omega : l ≤ j+1),
      show j+1-l+(r-(j+1))=r-l by omega] at e
    exact e
  rw [← List.singleton_append,← List.append_assoc,← word_succ _ lo]
  unfold word
  rw [← List.map_append,v]

theorem pivot (P : Reports A) (h : l < r) (g : Grant P l r b) :
    ∃ j, l ≤ j ∧ j < r ∧ 0 < P.multiplicity ⟨l,r,j⟩ ∧ P.multiplicity ⟨l,r,j⟩ ≤ b ∧
      Grant P l j (b-P.multiplicity ⟨l,r,j⟩) ∧
      Grant P (j+1) r (b-P.multiplicity ⟨l,r,j⟩) := by
  obtain ⟨j,cent,small⟩ := pivot_exists P h
  have bounds : l ≤ j ∧ j < r := by
    simp only [Interval.Central,Interval.left,Interval.right,Interval.len] at cent
    omega
  obtain ⟨le,left⟩ := g.drop cent small (.inl ⟨rfl,rfl⟩)
  have right := (g.drop cent small (.inr ⟨rfl,rfl⟩)).2
  refine ⟨j,bounds.1,bounds.2,?_,le,left,right⟩
  change 0 < freq (word P.desc l r) (P.desc j)
  rw [word_split P.desc bounds.1 bounds.2,at_cut]
  omega

end WordSeparation.Gap.Probe
