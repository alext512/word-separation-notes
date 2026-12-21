import WSA.Variation.Restriction
import WSA.Variation.Code

/-! The restricted functions compute encoded inputs up to the final copy of W. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {Q : Type} {T : Tab Q} {q t : ℕ} {u v w : Word} {x y : Q}

def DetOn.machine (h : DetOn T w) : Table Q := fun b i =>
  if p : RowLive T w i then Classical.choose (h [b] i p).exists else i

theorem DetOn.next (h : DetOn T w) (b : Bool) (a : RowLive T w x) :
    Path T (frontCode w b) x (h.machine b x) ∧ RowLive T w (h.machine b x) := by
  rw [machine,dif_pos a]
  exact Classical.choose_spec (h [b] x a).exists

theorem front_cons (w : Word) (b : Bool) (u : Word) :
    frontWord w (b::u) = frontCode w b ++ frontWord w u := by
  simp only [frontWord,List.flatMap_cons,List.append_assoc]

theorem live_front (a : Path T (frontWord w u) x y) : RowLive T w x := by
  cases u with
  | nil => exact ⟨y,a⟩
  | cons b u =>
    rw [front_cons, frontCode,List.append_assoc] at a
    exact RowLive.prefix ⟨y,a⟩

theorem DetOn.compute (h : DetOn T w) (u : Word) (x y : Q) :
    Path T (frontWord w u) x y ↔ RowLive T w x ∧ Path T w (run h.machine u x) y := by
  induction u generalizing x with
  | nil => exact ⟨fun p => ⟨⟨y,p⟩,p⟩,fun p => p.2⟩
  | cons b u ih =>
    rw [front_cons,path_append,run_cons]
    constructor
    · rintro ⟨j,g,k⟩
      have m := live_front k
      have a : RowLive T w x := RowLive.prefix (v := [b]) ⟨j,g⟩
      have d := (h [b] x a).unique (y₁ := j) ⟨g,m⟩ (h.next b a)
      rw [← d]
      exact ⟨a,(ih j).mp k |>.2⟩
    · rintro ⟨a,g⟩
      obtain ⟨r,k⟩ := h.next b a
      exact ⟨_,r,(ih _).mpr ⟨k,g⟩⟩

variable [Fintype Q]

theorem Restriction.det (h : Restriction q t w) (size : Fintype.card Q ≤ q)
    (st : Strong T) (e : EU T) (s : RotorClass T t) : DetOn T w := by
  obtain ⟨k,d⟩ := h Q size T st e s
  by_cases a : CompletePaths T
  · exact d a
  · rintro _ i ⟨j,p⟩
    have g := (support _ _ _ _).mpr p
    simp [k a] at g

theorem front_paths (h : Restriction q t w) (id : EqualAction (Fin q) u v)
    (size : Fintype.card Q ≤ q) (st : Strong T) (e : EU T) (s : RotorClass T t) :
    Path T (frontWord w u) = Path T (frontWord w v) := by
  have d := h.det size st e s
  obtain ⟨C,c⟩ := asCover Q
  funext x y
  apply propext
  rw [d.compute,d.compute,id.down C (c.le.trans size) d.machine x]

end
end WSA
