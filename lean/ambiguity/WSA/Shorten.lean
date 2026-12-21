import WSA.Reverse

/-!
Prescribe a bounded number of forward and backward subset observations.
Removing a repeated pair of observations preserves both. This gives
polynomial length in 2^q without estimating permutation word diameters.
-/
namespace WSA
open ReversalCore
open scoped Classical
noncomputable section

variable {N : Tab ℕ} {S R U V : Set ℕ} {q k : ℕ} {u v w : Word}

def view (q : ℕ) (S : Set ℕ) : Set (Fin q) := fun i => i.val ∈ S

theorem ClosedAt.after_eq (c : ClosedAt N q)
    (h : view q (after N u S) = view q (after N v S)) : after N u S = after N v S := by
  ext i
  by_cases a : i < q
  · exact Set.ext_iff.mp h ⟨i,a⟩
  · have b := Nat.le_of_not_gt a
    rw [((c.word u) i b).after,((c.word v) i b).after]

theorem ClosedAt.back_eq (c : ClosedAt N q)
    (h : view q (back N u S) = view q (back N v S)) : back N u S = back N v S := by
  simp only [back_rev] at h ⊢
  exact c.rev.after_eq h

def Observes {I : Type} (N : Tab ℕ) (F G : I → Set ℕ) (u v : Word) : Prop :=
  (∀ i, after N u (F i) = after N v (F i)) ∧ (∀ i, back N u (G i) = back N v (G i))

theorem shorten_observations {I : Type} [Fintype I] (c : ClosedAt N q)
    (F G : I → Set ℕ) (w : Word) :
    ∃ v, Observes N F G v w ∧ v.length < 2^(2*q*Fintype.card I) := by
  obtain ⟨v,p,minimal⟩ := ReversalCore.minimize (P := fun v => Observes N F G v w)
    ⟨w,fun _ => rfl,fun _ => rfl⟩ List.length
  refine ⟨v,p,?_⟩
  let Z := (I → Set (Fin q)) × (I → Set (Fin q))
  let record (n : ℕ) : Z := (fun i => view q (after N (v.take n) (F i)),
    fun i => view q (back N (v.drop n) (G i)))
  have count : Fintype.card Z = 2^(2*q*Fintype.card I) := by
    simp only [Z,Fintype.card_prod,Fintype.card_fun,Fintype.card_set,Fintype.card_fin,
      ← pow_mul,← pow_add]
    congr 1
    ring
  obtain ⟨xs,len,mem⟩ := cover (Q := Z)
  by_contra! h
  obtain ⟨i,j,lt,le,eq⟩ := collision xs ((len.trans count).le.trans h) record
    (fun _ _ => mem _)
  have f (a : I) : after N (v.take i) (F a) = after N (v.take j) (F a) :=
    c.after_eq (congrFun (congrArg Prod.fst eq) a)
  have g (a : I) : back N (v.drop i) (G a) = back N (v.drop j) (G a) :=
    c.back_eq (congrFun (congrArg Prod.snd eq) a)
  have keep : Observes N F G (v.take i ++ v.drop j) w := by
    constructor
    · intro a
      rw [after_append,f,← after_append,List.take_append_drop,p.1]
    · intro a
      rw [back_append,← g,← back_append,List.take_append_drop,p.2]
  have no := minimal _ keep
  rw [List.length_append,List.length_take,List.length_drop] at no
  omega

def stepCost (q : ℕ) := 2^(8*q)

def quad (a b c d : Set ℕ) (i : Fin 4) :=
  if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d

theorem shorten_four (c : ClosedAt N q) (w : Word) (A B C D E F G H : Set ℕ) :
    ∃ v, v.length ≤ stepCost q ∧
      after N v A = after N w A ∧ after N v B = after N w B ∧
      after N v C = after N w C ∧ after N v D = after N w D ∧
      back N v E = back N w E ∧ back N v F = back N w F ∧
      back N v G = back N w G ∧ back N v H = back N w H := by
  obtain ⟨v,⟨a,b⟩,l⟩ := shorten_observations c (quad A B C D) (quad E F G H) w
  rw [Fintype.card_fin,show 2*q*4 = 8*q by omega] at l
  exact ⟨v,l.le,a 0,a 1,a 2,a 3,b 0,b 1,b 2,b 3⟩

theorem shorten_pinned (c : ClosedAt N q) (size : q ≤ k+2) (p : Pins N k w)
    (A B C D : Set ℕ) :
    ∃ v, v.length ≤ stepCost q ∧ Pins N k v ∧
      after N v A = after N w A ∧ after N v B = after N w B ∧
      back N v C = back N w C ∧ back N v D = back N w D := by
  obtain ⟨v,l,a,b,x,y,g,h,z,t⟩ := shorten_four c w A B {k} {k+1} C D {k} {k+1}
  refine ⟨v,l,?_,a,b,g,h⟩
  intro i hi
  by_cases ik : i = k
  · subst i
    exact Rigid.of_sets (x.trans (p k le_rfl).fwd) (z.trans (p k le_rfl).bwd)
  by_cases ii : i = k+1
  · subst i
    exact Rigid.of_sets (y.trans (p _ (by omega)).fwd) (t.trans (p _ (by omega)).bwd)
  exact c.word _ _ (by omega)

theorem short_tight (c : ClosedAt N q) (size : q ≤ k+2) (p : Pins N k w)
    (h : Tight N w S R) :
    ∃ v, v.length ≤ stepCost q ∧ Pins N k v ∧ Tight N v S R := by
  obtain ⟨v,l,a,b,_,g,_⟩ := shorten_pinned c size p S ∅ Rᶜ ∅
  exact ⟨v,l,a,b.trans h.out,g.trans h.inv⟩

end
end WSA
