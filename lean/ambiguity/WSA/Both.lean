import WSA.Toggle

/-! Why the permutation must come last in the two-direction construction. -/
namespace WSA
open ReversalCore
open scoped Classical
noncomputable section

variable {Q : Type} {T : Tab Q} {a b s : Q} {U V C D : Word} {n l r q m L : ℕ}

def Swap (T : Tab Q) (w : Word) (a b : Q) :=
  Single T w a b ∧ Single T w b a

theorem Swap.power (h : Swap T U a b) (n : ℕ) :
    (Single T (copies U n) a a ∧ Single T (copies U n) b b) ∨
    Swap T (copies U n) a b := by
  induction n with
  | zero => exact Or.inl ⟨Single.nil _,Single.nil _⟩
  | succ n ih =>
    rw [copies_succ]
    rcases ih with g|g
    · exact Or.inr ⟨h.1.cat g.2,h.2.cat g.1⟩
    · exact Or.inl ⟨h.1.cat g.2,h.2.cat g.1⟩

theorem Swap.mid (h : Swap T U a b) (n : ℕ) :
    Swap T (WSA.mid n U U) a b := by
  rcases h.power n with g|g
  · exact ⟨(g.1.cat h.1).cat g.2,(g.2.cat h.2).cat g.1⟩
  · exact ⟨(g.1.cat h.2).cat g.1,(g.2.cat h.1).cat g.2⟩

theorem Swap.projection (h : Swap T U a b) (x : Single T V a a) (y : Dead T V b) (n : ℕ) :
    (Single T (WSA.mid n U V) a a ∧ Dead T (WSA.mid n U V) b) ∨
    (Single T (WSA.mid n U V) b b ∧ Dead T (WSA.mid n U V) a) := by
  rcases h.power n with g|g
  · exact Or.inl ⟨(g.1.cat x).cat g.1,(g.2.kill y).cat _⟩
  · exact Or.inr ⟨(g.2.cat x).cat g.1,(g.1.kill y).cat _⟩

theorem Swap.separates (h : Swap T C a b) (fix : Single T D a a) (ne : a ≠ b) (n : ℕ) :
    ∃ x y, x ≠ y ∧ Single T (block n D C C) a x ∧ Single T (block n D D C) a y := by
  have p := fix.repeat (n^2)
  rcases h.power (n^2) with g|g
  · exact ⟨b,a,ne.symm,(p.cat h.1).cat g.2,(p.cat fix).cat g.1⟩
  · exact ⟨a,b,ne,(p.cat h.1).cat g.2,(p.cat fix).cat g.1⟩

theorem Controls.outputs (Z : Controls T a b n l) :
    ∃ t x y, x ≠ y ∧ Single T (backward n Z.U Z.V Z.U) t x ∧
      Single T (backward n Z.U Z.V Z.V) t y := by
  have h : Swap T Z.U a b := ⟨Z.ua,Z.ub⟩
  have g := h.mid n
  rcases h.projection Z.va Z.vb n with f|f
  · exact ⟨a,g.separates f.1 Z.ne n⟩
  · have g' : Swap T (mid n Z.U Z.U) b a := ⟨g.2,g.1⟩
    exact ⟨b,g'.separates f.1 Z.ne.symm n⟩

theorem Controls.both [Fintype Q] (Z : Controls T a b n l)
    (size : Fintype.card Q ≤ q) (rot : Rotates T) (len : expand n * l ≤ L) :
    ∃ v u, PairAt L v u ∧ Shared q v u ∧ n < min (p v u) (p u v) := by
  obtain ⟨_,_,_,ne,left,right⟩ := Z.outputs
  have bound : (backward n Z.U Z.V Z.U).length ≤ L := by
    rw [len_backward n Z.bal.len]
    exact (Nat.mul_le_mul_left _ Z.len).trans len
  exact ⟨_,_,shared_pad size rot left right ne (Z.bal.backward n) bound Z.equal.backward⟩

def bothCost (m n l r : ℕ) := expand n * (3*choiceCost m n l + 11*r)

theorem Eraser.both [Fintype Q] (E : Eraser T s {a,b} m l) (W : Wiring T s a b r)
    (room : n+1 < m) (size : Fintype.card Q ≤ q) (rot : Rotates T)
    (len : bothCost m n l r ≤ L) :
    ∃ v u, PairAt L v u ∧ Shared q v u ∧ n < min (p v u) (p u v) := by
  obtain ⟨Z⟩ := E.toggle room
  exact (Z.controls W).both size rot len

end
end WSA
