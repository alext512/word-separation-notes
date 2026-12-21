import WSA.Variation.CorePerm
import WSA.Variation.RotorIdentity

/-! Forcing all outer and internal coding boundaries onto cyclic sites. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {Q : Type} [Fintype Q] {T : Tab Q} {q t s : ℕ} {u v : Word}

def spaces (T : Tab Q) (s : ℕ) := derived T (CyclicSites T) (spaceCode s)

theorem space_begin (s : ℕ) (b : Bool) : ∃ v, spaceCode s b = zeroRun s ++ v := by
  cases b
  · exact ⟨[],by simp [spaceCode]⟩
  · exact ⟨[true]++zeroRun s,by simp [spaceCode]⟩

theorem space_end (s : ℕ) (b : Bool) : ∃ v, spaceCode s b = v ++ zeroRun s := by
  cases b
  · exact ⟨[],rfl⟩
  · exact ⟨zeroRun s ++ [true],rfl⟩

theorem space_lift (e : EU T) (l : Fintype.card Q ≤ s) (w u : Word) (i j : Q) :
    Path T ((u++zeroRun s) ++ (w.flatMap (spaceCode s) ++ zeroRun s)) i j ↔
      ∃ a b : CyclicSites T, Path T (u++zeroRun s) i a.val ∧
        Path (spaces T s) w a b ∧ Path T (zeroRun s) b.val j := by
  induction w generalizing i u with
  | nil =>
    rw [List.flatMap_nil,List.nil_append,path_append]
    constructor
    · rintro ⟨a,h,g⟩
      have m : a ∈ CyclicSites T := e.cyclic_cut l h (v := []) (by simpa using g)
      exact ⟨⟨a,m⟩,⟨a,m⟩,h,rfl,g⟩
    · rintro ⟨a,b,h,k,g⟩
      change a=b at k
      subst b
      exact ⟨_,h,g⟩
  | cons c w ih =>
    rw [List.flatMap_cons,List.append_assoc (spaceCode s c),path_append]
    obtain ⟨x,hx⟩ := space_begin s c
    obtain ⟨y,hy⟩ := space_end s c
    constructor
    · rintro ⟨a,h,g⟩
      have m : a ∈ CyclicSites T := by
        rw [hx,List.append_assoc] at g
        exact e.cyclic_cut l h g
      rw [hy] at g
      obtain ⟨z,b,k,p,d⟩ := (ih y a).mp g
      rw [← hy] at k
      exact ⟨⟨a,m⟩,b,h,⟨z,k,p⟩,d⟩
    · rintro ⟨a,b,h,⟨z,k,p⟩,d⟩
      refine ⟨a.val,h,?_⟩
      rw [hy]
      apply (ih y a.val).mpr
      exact ⟨z,b,by rw [← hy]; exact k,p,d⟩

theorem space_paths (e : EU T) (l : Fintype.card Q ≤ s)
    (g : Path (spaces T s) u = Path (spaces T s) v) :
    Path T (spaceWord s u) = Path T (spaceWord s v) := by
  funext i j
  apply propext
  have a := space_lift e l u [] i j
  have b := space_lift e l v [] i j
  rw [g] at a
  simpa only [spaceWord,List.nil_append,List.append_assoc] using a.trans b.symm

def Flattens (q t s : ℕ) :=
  ∀ (Q : Type) [Fintype Q], Fintype.card Q ≤ q → ∀ f : Equiv.Perm Q, PrimeCycles (f^s) t

theorem spaces_class (size : Fintype.card Q ≤ q) (e : EU T) (flat : Flattens q t s) :
    RotorClass (spaces T s) t := by
  obtain ⟨f,g⟩ := e.cyclic_perm
  exact ⟨f^s,cyclic_power e g s,flat _ ((card_inside _).trans size) f⟩

theorem AgreeRotor.space (h : AgreeRotor q t u v) (flat : Flattens q t s) (l : q ≤ s) :
    AgreeEU q (spaceWord s u) (spaceWord s v) := by
  intro Q _ size T e
  have a := h _ ((card_inside _).trans size) (spaces T s) (e.derived _ _)
    (spaces_class size e flat)
  rw [e.indicator,e.indicator,space_paths e (size.trans l) a]

end
end WSA
