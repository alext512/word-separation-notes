import Gap.Marker
import Finite.Ratio
import Mathlib.Data.List.Induction

/-! A finite summary stable under appending one letter gives a complete
separator with one state per listed summary. -/
namespace WordSeparation.Gap
open ReversalCore

variable {α β : Type} {n m k i : Nat} {u v : Bits}
    {f : Bits → α} {g : Bits → β}

def Stable (f : Bits → α) := ∀ x y, f x = f y → ∀ b : Bool, f (x++[b]) = f (y++[b])

def Budget (n : Nat) (f : Bits → α) :=
  ∃ vs : List α, vs.length ≤ n ∧ ∀ x, f x ∈ vs

theorem Budget.mul (a : Budget n f) (b : Budget m g) :
    Budget (n*m) (fun x => (f x,g x)) := by
  obtain ⟨xs,l,h⟩ := a
  obtain ⟨ys,r,t⟩ := b
  refine ⟨combine Prod.mk xs ys,?_,fun x => mem_combine _ (h x) (t x)⟩
  rw [combine_length]
  exact Nat.mul_le_mul l r

theorem Budget.limit (a : Budget n f) (h : n ≤ m) : Budget m f := by
  obtain ⟨xs,l,t⟩ := a
  exact ⟨xs,l.trans h,t⟩

theorem Budget.values {xs : List α} (h : ∀ x, (f x : α) ∈ (xs : List α)) : Budget xs.length f :=
  ⟨xs,Nat.le_refl _,h⟩

theorem bounded_nat {f : Bits → Nat} (h : ∀ x, f x < n) : Budget n f :=
  ⟨List.range n,by simp,fun x => List.mem_range.mpr (h x)⟩

theorem summary (bd : Budget n f) (h : Stable f) (ne : f u ≠ f v) :
    DAtMost n u v := by
  classical
  obtain ⟨xs,le,ok⟩ := bd
  have found (x : Bits) : ∃ i : Fin xs.length, xs.get i = f x :=
    List.mem_iff_get.mp (ok x)
  let code := fun x => Classical.choose (found x)
  have read (x) : xs.get (code x) = f x := Classical.choose_spec (found x)
  let rep (i : Fin xs.length) := if p : ∃ x, code x = i then Classical.choose p else []
  have same (x : Bits) : f (rep (code x)) = f x := by
    have e : ∃ y, code y = code x := ⟨x,rfl⟩
    rw [← read,← read x,show code (rep (code x)) = code x from by
      unfold rep
      rw [dif_pos e]
      exact Classical.choose_spec e]
  let T : Table (Fin xs.length) := fun b i => code (rep i ++ [b])
  have represents (x : Bits) : ∃ y, run T x (code []) = code y ∧ f y = f x := by
    induction x using List.reverseRecOn with
    | nil => exact ⟨[],rfl,rfl⟩
    | append_singleton x b ih =>
      obtain ⟨y,e,d⟩ := ih
      refine ⟨rep (code y) ++ [b],?_,h _ _ ((same y).trans d) b⟩
      rw [run_append,e]
      rfl
  have runOk (x : Bits) : xs.get (run T x (code [])) = f x := by
    obtain ⟨y,e,d⟩ := represents x
    rw [e,read,d]
  refine ⟨_,le,⟨code [],fun i => f u = xs.get i,T⟩, (runOk u).symm,?_⟩
  exact fun hv => ne (Eq.trans hv (runOk v))

theorem relax (h : DAtMost n u v) (le : n ≤ m) : DAtMost m u v := by
  obtain ⟨q,b,M,s⟩ := h
  exact ⟨q,b.trans le,M,s⟩

theorem deterministic (h : DAtMost n u v) : NAtMost n u v := by
  obtain ⟨q,b,M,yes,no⟩ := h
  let T : RelationTable (Fin q) := fun a x y => M.table a x = y
  have path (w : Bits) (x y : Fin q) : Path T w x y ↔ run M.table w x = y := by
    induction w generalizing x with
    | nil => rfl
    | cons a w ih => simp [Path,T,ih]
  refine ⟨q,b,⟨M.start,M.final,T⟩,⟨_,yes,(path _ _ _).mpr rfl⟩,?_⟩
  rintro ⟨y,fy,p⟩
  apply no
  change M.final (run M.table v M.start)
  rw [(path _ _ _).mp p]
  exact fy

def early (i : Nat) (x : Bits) := (min x.length (i+1),x[i]?)

theorem early_budget (i : Nat) : Budget ((i+2)*3) (early i) :=
  Budget.mul (bounded_nat (f:=fun x => min x.length (i+1)) (by intro; dsimp; omega))
    (show Budget 3 (fun x : Bits => x[i]?) from ⟨[none,some false,some true],by decide,by
      intro x
      change x[i]? ∈ [none,some false,some true]
      cases x[i]? with
      | none => simp
      | some b => cases b <;> simp⟩)

theorem early_stable (i : Nat) : Stable (early i) := by
  intro x y he b
  obtain ⟨a,d⟩ := Prod.mk.inj he
  refine Prod.ext ?_ ?_
  · simp only [early,List.length_append,List.length_singleton]
    omega
  change (x++[b])[i]? = (y++[b])[i]?
  by_cases lt : i < x.length
  · rw [List.getElem?_append_left lt,List.getElem?_append_left (by omega)]
    exact d
  rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
    show x.length = y.length by omega]

theorem quick (hi : i < 2*k) (ne : u[i]? ≠ v[i]?) : DAtMost (9*k) u v :=
  relax (summary (early_budget i) (early_stable i)
    (fun e => ne (Prod.mk.inj e).2)) (by omega)

end WordSeparation.Gap
