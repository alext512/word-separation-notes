import WSA.Stages

/-! A bounded tour of all marked sets in any order of nonincreasing cardinality. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {k q n i j : ℕ} {S R : Finset ℕ}

def teeth : Finset ℕ := {1,3,5,7,9,11}
def cap (k : ℕ) := Finset.range k \ teeth

theorem cap_shape (hk : 12 ≤ k) : Block k (cap k) ∧ (cap k).card + 6 = k := by
  have t : teeth ⊆ Finset.range k := by
    intro x h
    simp [teeth] at *
    omega
  have e : (cap k).card + 6 = k := by
    have r := Finset.card_sdiff_add_card_inter (Finset.range k) teeth
    rw [Finset.inter_eq_right.mpr t,show teeth.card = 6 by decide,Finset.card_range] at r
    exact r
  refine ⟨⟨fun i m => Finset.mem_range.mp (Finset.mem_sdiff.mp m).1,by omega,?_⟩,e⟩
  refine ⟨0,by omega,fun i hi => ?_⟩
  simp [cap,teeth,flag,Away] at *
  omega

theorem back_teeth (hk : 12 ≤ k) (h : k ≤ q) :
    Move (revTab (binaryTable q)) k {1} ↑teeth := by
  refine Move.trans (R := {1,3}) ?_ (Move.trans (R := {1,3,5}) ?_
    (Move.trans (R := {1,3,5,7}) ?_ (Move.trans (R := {1,3,5,7,9}) ?_ ?_)))
  · apply Move.dual (by omega) h (j := 0) (by omega)
    ext i
    simp [cell_in]; omega
  · apply Move.dual (by omega) h (j := 2) (by omega)
    ext i
    simp [cell_in]; omega
  · apply Move.dual (by omega) h (j := 4) (by omega)
    ext i
    simp [cell_in]; omega
  · apply Move.dual (by omega) h (j := 6) (by omega)
    ext i
    simp [cell_in]; omega
  · apply Move.dual (by omega) h (j := 8) (by omega)
    ext i
    simp [cell_in,teeth]; omega

theorem cap_test (hk : 12 ≤ k) (h : k ≤ q) :
    Test (binaryTable q) k 11 ↑(cap k) := by
  obtain ⟨w,p,e⟩ := (back_teeth hk h).rev
  obtain ⟨v,r,t⟩ := selector hk h (a := 1) (b := 11) (by omega) (by omega)
  refine ⟨w++v,p.cat r,?_⟩
  intro i hi y
  have iff : Path (binaryTable q) w i 1 ↔ i ∉ (cap k : Set ℕ) := by
    have b := Set.ext_iff.mp e i
    simpa [back,cap,hi] using b
  rw [path_append]
  constructor
  · rintro ⟨x,g,a⟩
    obtain ⟨rfl,z⟩ := (t _ (p.inside hi g) _).mp a
    exact ⟨iff.mp g,z⟩
  · rintro ⟨g,rfl⟩
    exact ⟨1,iff.mpr g,(t _ (by omega) _).mpr ⟨rfl,rfl⟩⟩

theorem square_up (hk : 12 ≤ k) (h : k ≤ q) (l : 10+n ≤ k) :
    Move (binaryTable q) k {11} ↑(square n) := by
  induction n with
  | zero => exact seed_stage hk h
  | succ n ih =>
    obtain ⟨⟨a,u⟩,_,⟨b,v⟩,⟨c,w⟩,_⟩ := shapes (k := k) (n := n) (by omega)
    obtain ⟨d,x⟩ := (shapes l).1
    have r := a.travel b (by omega) (by omega) h
    have s := c.travel d (by omega) (by omega) h
    exact ((ih (by omega)).trans r.move).trans ((grow_stage hk h n).trans s.move)

theorem square_down (hk : 12 ≤ k) (h : k ≤ q) (le : i ≤ j) (l : 10+j ≤ k) :
    Route (binaryTable q) k ↑(square j) ↑(square i) := by
  induction j,le using Nat.le_induction with
  | base => exact .refl _ _ _
  | succ j le ih =>
    obtain ⟨a,u⟩ := (shapes l).2.1
    obtain ⟨b,v⟩ := (shapes (n := j) (k := k) (by omega)).1
    exact (drop_stage hk h (j+1)).trans
      ((a.travel b (by omega) (by omega) h).trans (ih (by omega)))

theorem square_test (hk : 12 ≤ k) (h : k ≤ q) (l : 10+n ≤ k) :
    Test (binaryTable q) k 11 ↑(square n) := by
  suffices ∀ d m : ℕ, 10 + m + d = k → Test (binaryTable q) k 11 ↑(square m) from
    this (k-(10+n)) n (by omega)
  intro d
  induction d with
  | zero =>
    intro m e
    obtain ⟨a,u⟩ := (shapes (n := m) (k := k) (by omega)).1
    obtain ⟨b,v⟩ := cap_shape hk
    exact (cap_test hk h).via (a.travel b (by omega) (by omega) h)
  | succ d ih =>
    intro m e
    obtain ⟨a,u⟩ := (shapes (n := m) (k := k) (by omega)).2.2.2.2
    obtain ⟨b,v⟩ := (shapes (n := m+1) (k := k) (by omega)).1
    exact pre_stage hk h ((ih (m+1) (by omega)).via (a.travel b (by omega) (by omega) h))

theorem Good.stage (g : Good k S) :
    10+(S.card-4) ≤ k ∧ Block k (square (S.card-4)) ∧ (square (S.card-4)).card = S.card := by
  have l : 10+(S.card-4) ≤ k := by have := g.lo; have := g.hi; omega
  obtain ⟨a,e⟩ := (shapes l).1
  exact ⟨l,a,by have := g.lo; omega⟩

theorem Good.grow (g : Good k S) (hk : 12 ≤ k) (h : k ≤ q) :
    Move (binaryTable q) k {11} ↑S := by
  obtain ⟨l,a,e⟩ := g.stage
  exact (square_up hk h l).trans (a.travel g.toBlock e (by omega) h).move

theorem Good.shrink (g : Good k S) (f : Good k R) (le : R.card ≤ S.card)
    (hk : 12 ≤ k) (h : k ≤ q) : Route (binaryTable q) k ↑S ↑R := by
  obtain ⟨l,a,e⟩ := g.stage
  obtain ⟨_,b,d⟩ := f.stage
  exact (g.toBlock.travel a e.symm (by omega) h).trans
    ((square_down hk h (Nat.sub_le_sub_right le 4) l).trans
      (b.travel f.toBlock d (by omega) h))

theorem Good.erase (g : Good k S) (hk : 12 ≤ k) (h : k ≤ q) :
    Test (binaryTable q) k 11 ↑S := by
  obtain ⟨l,a,e⟩ := g.stage
  exact (square_test hk h l).via (g.toBlock.travel a e.symm (by omega) h)

end
end WSA
