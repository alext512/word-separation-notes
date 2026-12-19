import Gap.Detector
import Gap.Match
import Gap.Records

/-! The exact state cost of the longest qualifying prefix. Only phases
at which a real report affects the token need to be retained. -/
namespace WordSeparation.Gap.Match
open scoped Classical
noncomputable section

variable {w x y : Bits} {p : ℕ} {D : List ℕ}

def signal (w : Bits) (p : ℕ) (D : List ℕ) (x : Bits) : Option ℕ :=
  if Occurs w x x.length ∧ lab p x.length ∈ D then some (lab p x.length) else none

theorem signal_iff (l : 0 < w.length) (p : ℕ) (D : List ℕ) (x : Bits) :
    allows w x p D w.length ↔ (Occurs w x x.length ∧ lab p x.length ∈ D) := by
  by_cases f : w.length ≤ x.length
  · have z : x.length ≠ 0 := by omega
    simp [allows,ending,Occurs,lab,finish,z,f,ne_of_gt l]
  simp [allows,ending,Occurs,f]

theorem next_signal (l : 0 < w.length) (e : key w p D x = key w p D y) (u : Bool) :
    signal w p D (x++[u]) = signal w p D (y++[u]) := by
  have g : allows w (x++[u]) p D w.length ↔ allows w (y++[u]) p D w.length :=
    ⟨next_allowed e u le_rfl,next_allowed e.symm u le_rfl⟩
  have same : lab p (x++[u]).length = lab p (y++[u]).length := by
    simp only [lab,List.length_append,List.length_singleton,Nat.succ_ne_zero,if_false]
    exact congrArg Nat.succ ((phase e).add_right 1)
  rw [signal_iff l,signal_iff l] at g
  by_cases h : Occurs w (x++[u]) (x++[u]).length ∧ lab p (x++[u]).length ∈ D
  · rw [signal,signal,if_pos h,if_pos (g.mp h),same]
  rw [signal,signal,if_neg h,if_neg (mt g.mpr h)]

theorem key_budget (l : 0 < w.length) (pp : 0 < p) (D : List ℕ) :
    Budget (p + w.length * D.length) (key w p D) := by
  refine ⟨((List.range p).map (Prod.mk 0)) ++
    ReversalCore.combine Prod.mk (List.range w.length) D,by simp,?_⟩
  intro x
  obtain ⟨lt,⟨_,t⟩,_⟩ := best_spec l x p D
  dsimp only [key]
  apply List.mem_append.mpr
  by_cases h : best w x p D = 0
  · rw [if_pos h,h]
    exact .inl (List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.mod_lt _ pp),rfl⟩)
  rw [if_neg h]
  exact .inr (ReversalCore.mem_combine _ (List.mem_range.mpr lt) (t.resolve_left h))

theorem product {α : Type} {n : ℕ} {f : Bits → α} (l : 0 < w.length)
    (pp : 0 < p) (D : List ℕ) (bd : Budget n f)
    (step : ∀ a b, f a = f b → ∀ u : Bool,
      signal w p D (a++[u]) = signal w p D (b++[u]) → f (a++[u]) = f (b++[u]))
    (diff : f x ≠ f y) :
    ReversalCore.DAtMost ((p+w.length*D.length)*n) x y := by
  refine summary (Budget.mul (key_budget l pp D) bd) ?_ (fun h => diff (Prod.mk.inj h).2)
  intro a b eq u
  obtain ⟨k,t⟩ := Prod.mk.inj eq
  exact Prod.ext (next_key l k u) (step a b t u (next_signal l k u))

end
end WordSeparation.Gap.Match
