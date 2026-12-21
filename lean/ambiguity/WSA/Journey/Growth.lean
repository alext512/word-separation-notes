import WSA.Journey.Moves

/-! Forward growth and tight steps between vectors at the same or consecutive weights. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Journey

open Transport

variable {n q k s : ℕ} {S R : Finset ℕ}

theorem drop_stage (hk : 12 ≤ k) (h : k ≤ q) (n : ℕ) :
    Travel (binaryTable q) k q 1 ↑(square n) ↑(base3 n) := by
  apply Travel.local_step (by omega) h (j := 6) (by omega)
  · ext i
    simp [cell_out,square,base3,mem_pack]
    omega
  · ext i
    simp [cell_in,square,base3,mem_pack]
    omega

theorem grow_stage (hk : 12 ≤ k) (h : k ≤ q) (n : ℕ) :
    Reach (binaryTable q) k q 1 ↑(sprout n) ↑(plus8 n) := by
  apply Reach.local_step (by omega) h (j := 6) (by omega)
  ext i
  simp [cell_out,sprout,plus8,mem_pack]
  omega

theorem seed (hk : 12 ≤ k) (h : k ≤ q) (hs : s < k) :
    Reach (binaryTable q) k q 4 {s} ↑(square 0) := by
  refine (Reach.one hk h (j := 6) hs (by omega)).cat
    (Reach.cat (a := 1) (b := 2) (R := {4,6}) ?_
      (Reach.cat (a := 1) (b := 1) (R := {2,4,6}) ?_ ?_))
  · apply Reach.local_step (by omega) h (j := 4) (by omega)
    ext i
    simp [cell_out]
    omega
  · apply Reach.local_step (by omega) h (j := 2) (by omega)
    ext i
    simp [cell_out]
    omega
  · apply Reach.local_step (by omega) h (j := 0) (by omega)
    ext i
    simp [cell_out,square,mem_pack]
    omega

theorem build (hk : 12 ≤ k) (h : k ≤ q) (hs : s < k) (l : 10+n ≤ k) :
    Reach (binaryTable q) k q (4+3*n) {s} ↑(square n) := by
  induction n with
  | zero => exact seed hk h hs
  | succ n ih =>
    obtain ⟨⟨a,u⟩,_,⟨b,v⟩,⟨c,w⟩,_⟩ := shapes (k := k) (n := n) (by omega)
    obtain ⟨d,x⟩ := (shapes l).1
    have r := Travel.same (by omega) h a b (by omega)
    have t := Travel.same (by omega) h c d (by omega)
    exact (((ih (by omega)).cat r.reach).cat ((grow_stage hk h n).cat t.reach)).weaken (by omega)

theorem grow (hk : 12 ≤ k) (h : k ≤ q) (hs : s < k) (g : Good k S) :
    Reach (binaryTable q) k q (3*k) {s} ↑S := by
  obtain ⟨l,a,e⟩ := g.stage
  exact ((build hk h hs l).cat (Travel.same (by omega) h a g.toBlock e).reach).weaken (by omega)

/-- In particular, every weight in the printed interval really occurs. -/
theorem weight (l : 6 ≤ n) (u : n + 6 ≤ k) : ∃ X, Good k X ∧ X.card = n := by
  obtain ⟨d,e⟩ := (shapes (show 10+(n-4) ≤ k by omega)).1
  exact ⟨_,⟨d,by omega,by omega⟩,by omega⟩

theorem next_vector (hk : 12 ≤ k) (h : k ≤ q) (g : Good k S) (f : Good k R)
    (le : R.card ≤ S.card) (adj : S.card ≤ R.card+1) :
    Travel (binaryTable q) k q 3 ↑S ↑R := by
  by_cases same : S.card = R.card
  · exact (Travel.same (by omega) h g.toBlock f.toBlock same).weaken (by decide)
  obtain ⟨l,a,e⟩ := g.stage
  obtain ⟨b,d⟩ := (shapes l).2.1
  have x := Travel.same (by omega) h g.toBlock a e.symm
  have z := Travel.same (by omega) h b f.toBlock (by have := g.lo; omega)
  exact (x.cat (drop_stage hk h _)).cat z

end Journey

end
end WSA
