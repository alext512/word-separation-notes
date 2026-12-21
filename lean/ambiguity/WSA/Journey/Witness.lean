import WSA.Journey.Tour

/-! The full traversal in V1 §§13–14, including the exchanges, counted cuts and balanced partner. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Journey

open Transport

variable {q k m : ℕ} {B : Word} {X : Fin m → Finset ℕ} {C : Cuts B m}

def budget (k q m : ℕ) := (3*m+7*k+1)*cost q

structure Visit (k q : ℕ) (X : Fin m → Finset ℕ) (C : Cuts B m) : Prop where
  length : B.length ≤ budget k q m
  order : OrderedCuts C
  dead : Dead (binaryTable q) B 11
  pins : Pins (binaryTable q) k B
  prefixPins : ∀ i, Pins (binaryTable q) k (C.pre i)
  masks : ∀ i, endsAt (binaryTable q) (C.pre i) 11 = ↑(X i)
  suffixes : ∀ i, Finish (binaryTable q) k 11 ↑(X i) (C.post i)
  gaps : Gaps (binaryTable q) k q (fun i => ↑(X i)) C

theorem Visit.delete (a : Visit k q X C) (x : Sorted k X) (i j : Fin m) (lt : i < j) :
    Single (binaryTable q) (C.skip i j) 11 11 ∧ Pins (binaryTable q) k (C.skip i j) := by
  have b := a.suffixes j
  exact ⟨b.restore (fun _ m => (x.good i).inside _ m) (a.masks i)
    (fun p => (x.order i j lt).2 (Finset.coe_subset.mp p)), (a.prefixPins i).cat b.pins⟩

theorem visit (hk : 18 ≤ k) (h : k ≤ q) (big : q < m)
    (x : Sorted k X) (c : m = mCount k) :
    ∃ (B : Word) (C : Cuts B m), Visit k q X C := by
  let z : Fin m := ⟨0,by omega⟩
  let Y : Fin m → Set ℕ := fun i => ↑(X i)
  obtain ⟨w,l,p,r,e⟩ := exchange hk h
  have start (i : Fin m) (hi : i.val = 0) : Travel (binaryTable q) k q 3 (Y z) (Y i) := by
    have d : i = z := Fin.ext hi
    rw [d]
    exact .refl _ _ _ _ _
  obtain ⟨B,C,t⟩ := tour Y start
    (fun _ _ d => x.step c (by omega) h d) (fun d => by omega)
    (fun i d => close (by omega) h (x.good i) (x.last c (by omega) d) l p r)
  obtain ⟨u,a,b,g⟩ := grow (by omega : 12 ≤ k) h (by omega : 0 < k) (x.good z)
  have f : endsAt (binaryTable q) (w ++ u) 11 = Y z := by
    rw [← after_singleton,after_append,e.fwd,g]
  have sub : Y z ⊆ work k := fun i m => (x.good z).inside i m
  refine ⟨_,C.prepend (w++u),?_,t.order.prepend _,t.close.kill sub f,
    (p.cat b).cat t.close.pins,fun i => (p.cat b).cat (t.cuts i).1,?_,
    fun i => (t.cuts i).2.2,t.gaps.prepend _⟩
  · have l' := t.length
    rw [List.length_append,List.length_append,budget,
      show 3*m+7*k+1 = (1+3*k)+(m*3+4*k) by omega,Nat.add_mul,Nat.add_mul,one_mul]
    omega
  · intro i
    change endsAt _ ((w++u)++C.pre i) 11 = _
    rw [ends_append,f,(t.cuts i).2.1.out]

theorem witness (hk : 18 ≤ k) (h : k ≤ q) (big : q < mCount k) :
    ∃ (E : Eraser (binaryTable q) 11 (Tail k) (mCount k) (budget k q (mCount k)))
      (X : Fin (mCount k) → Finset ℕ),
      Sorted k X ∧ Visit k q X E.cuts ∧
      (∀ A, Good k A → ∃! i, X i = A) ∧
      ∃ i j, i < j ∧ q ∣ restore E.cuts i j false ∧ E.G = filler E.cuts i j ++ E.cuts.skip i j := by
  obtain ⟨X,g,o⟩ := cut_order k
  have x : Sorted k X := ⟨g,o⟩
  obtain ⟨B,C,t⟩ := visit hk h big x rfl
  have h' := balance_table (by omega : 11 ≤ k) (by omega : 0 < q)
  obtain ⟨i,j,lt,e⟩ := collision_mod (fun i => (C.pre i).count false) h'.pos big
  have div : q ∣ restore C i j false := (Nat.modEq_iff_dvd' (t.order i j lt _)).mp e
  have f (y : ℕ) (a : Single (binaryTable q) [true] y y) :
      Single (binaryTable q) (filler C i j) y y :=
    (h'.zero _ div y).cat (a.replicate _)
  have skip := t.delete x
  have keep : ∀ y ∈ Tail k, Single (binaryTable q) B y y ∧
      Single (binaryTable q) (filler C i j ++ C.skip i j) y y ∧
      ∀ a b, a < b → Single (binaryTable q) (C.skip a b) y y :=
    fun y hy => ⟨(t.pins y hy).out,(f _ (h'.pins y hy).out).cat ((skip i j lt).2 y hy).out,
      fun a b d => ((skip a b d).2 y hy).out⟩
  let E : Eraser (binaryTable q) 11 (Tail k) (mCount k) (budget k q (mCount k)) :=
    ⟨B,_,C,t.order.strict t.dead (fun _ _ d => (skip _ _ d).1),t.length,
      filler_balanced t.order lt,t.dead,(f _ h'.seed).cat (skip i j lt).1,
      fun _ _ d => (skip _ _ d).1,keep⟩
  exact ⟨E,X,x,t,x.cover rfl,i,j,lt,div,rfl⟩

end Journey

end
end WSA
