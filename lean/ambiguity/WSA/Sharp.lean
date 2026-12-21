import WSA.Rotor

/-! A balanced chain example with n+1 cuts, establishing the need for the extra coordinate. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {r n : ℕ} {i j : Fin r}

def chain (r : ℕ) : Tab (Fin r)
  | false => fun x y => x.val + 1 = y.val
  | true => fun _ y => y.val = 0

theorem chain_partial (r : ℕ) : PartialTable (chain r) := by
  intro b x y z h e
  apply Fin.ext
  cases b
  · exact h.symm.trans e
  · exact h.trans e.symm

theorem chain_zeros (n : ℕ) : Path (chain r) (zeros n) i j ↔ i.val + n = j.val := by
  induction n generalizing i with
  | zero => simp [zeros,Fin.ext_iff]
  | succ n ih =>
    rw [zeros,List.replicate_succ,path_cons]
    constructor
    · rintro ⟨z,e,h⟩
      change i.val+1=z.val at e
      have := (ih (i := z)).mp h
      omega
    · intro h
      let z : Fin r := ⟨i.val+1,by omega⟩
      exact ⟨z,rfl,(ih (i := z)).mpr (by simp [z]; omega)⟩

def stopChain (r : ℕ) := zeros r ++ [true,true]
def passChain (r : ℕ) := zeros (r-1) ++ [true,false,true]

def chainCuts (r : ℕ) : Cuts (stopChain r) (r+1) where
  pre i := zeros i.val
  post i := zeros (r-i.val) ++ [true,true]
  split i := by
    rw [← List.append_assoc,zeros,zeros,← List.replicate_add,
      Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
    rfl

theorem chain_balanced (hr : 2 ≤ r) : Balanced (passChain r) (stopChain r) := by
  apply balanced_of_counts
  intro b
  cases b <;> simp [passChain,stopChain,zeros,List.count_replicate]
  omega

theorem stop_dead (x : Fin r) : Dead (chain r) (stopChain r) x := by
  have t : Dead (chain r) (zeros r) x := by
    rw [dead_iff]
    intro y
    rw [chain_zeros]
    omega
  exact t.cat _

theorem chain_reset (z : Fin r) (hz : z.val = 0) (n : ℕ) (l : n < r) :
    Single (chain r) (zeros n ++ [true]) z z := by
  rw [single_iff]
  intro y
  rw [path_append,path_bit]
  constructor
  · rintro ⟨a,_,t⟩
    exact Fin.ext (t.trans hz.symm)
  · rintro rfl
    exact ⟨⟨n,l⟩,(chain_zeros n).mpr (by simp [hz]),hz⟩

theorem chain_fixes (hr : 2 ≤ r) (z : Fin r) (hz : z.val = 0) :
    Single (chain r) (passChain r) z z ∧
      ∀ w ∈ (chainCuts r).family (passChain r), Single (chain r) w z z := by
  have g : Single (chain r) (passChain r) z z := by
    have t := (chain_reset z hz (r-1) (by omega)).cat (chain_reset z hz 1 (by omega))
    rw [List.append_assoc] at t
    exact t
  refine ⟨g,fun w p => ?_⟩
  rcases (chainCuts r).mem_family.mp p with rfl|⟨i,j,h,rfl⟩
  · exact g
  · change Single _ (zeros i.val ++ (zeros (r-j.val) ++ [true,true])) _ _
    rw [← List.append_assoc,zeros,zeros,← List.replicate_add]
    have t := (chain_reset z hz (i.val+(r-j.val)) (by omega)).cat
      (chain_reset z hz 0 (by omega))
    rw [List.append_assoc] at t
    exact t

/-- All concatenations from the list fail for the r-state test table.
In particular no choice of return word can raise m-2 to m-1. -/
theorem extra_coordinate (hr : 2 ≤ r) :
    ∃ (B G : Word) (C : Cuts B (r+1)) (T : Tab (Fin r)),
      Balanced G B ∧ EU T ∧ (∀ x, Dead T B x) ∧
      ∀ (e : Word) (l : ℕ), Made (C.family G) e l →
        val T (choice r e G) ≠ val T (choice r e B) := by
  let z : Fin r := ⟨0,by omega⟩
  obtain ⟨g,h⟩ := chain_fixes hr z rfl
  refine ⟨_,_,chainCuts r,chain r,chain_balanced hr,(chain_partial r).eu,stop_dead,?_⟩
  intro e l a eq
  have t := a.fixed h
  have x := (t.choice g r).path
  have y := (stop_dead z).choice t r
  rw [← support,eq,support] at x
  exact dead_iff.mp y _ x

end
end WSA
