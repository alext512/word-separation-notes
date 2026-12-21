import Reference.Natural.Paper
import WSA.Records
import WSA.Mean.Rows
import WSA.Partition.RealRank

/-! A closed statement of the conventions and all six numbered claims of Version 1.
The supporting lemmas are universal also in some cases omitted by the paper.
The choices of W in §4 and of e in §§10–11 precede all choices of tables. -/
namespace WSA
open ReversalCore Real
open scoped Classical
noncomputable section

structure Frozen : Prop where
  costs : ∀ v u : Word, v ≠ u →
    IsLeast {k : ℕ | ∃ (R : Type) (_ : Fintype R) (B : ReversalCore.NFA R),
      Fintype.card R = k ∧ B.separates v u} (d v u) ∧
    IsLeast {k : ℕ | ∃ (R : Type) (_ : Fintype R) (B : ReversalCore.NFA R),
      Fintype.card R = k ∧ (∃ P : Polynomial ℝ, ∀ L : ℕ, (ambiguity B L : ℝ) ≤ P.eval (L : ℝ)) ∧
        B.separates v u} (p v u)
  one : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ L ≥ N, ∃ v u,
    PairAt L v u ∧ c * (log L)^2 / log (log L) ≤ (min (p v u) (p u v) : ℝ)
  two : ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∃ q₀ : ℕ, ∀ q ≥ q₀, ∀ L : ℕ,
    Real.exp (K*q*2^q) ≤ L →
    (∃ v u, PairAt L v u ∧ d v u = q ∧ (1-ε)*2^q ≤ (p v u : ℝ)) ∧
    (∃ v u, PairAt L v u ∧ Shared q v u ∧ max (d v u) (d u v) ≤ q ∧
      (1-ε)*2^(q-2) ≤ (min (p v u) (p u v) : ℝ))
  three : ∀ (Q : Type) [Fintype Q] (n : ℕ) (X Y : Rel Q),
    Fintype.card Q ≤ n → OnCycle X Y →
    let C := rp X (2*n+1)
    let E := rp X n ⨾ Y ⨾ rp X n
    let j := n^2
    (rp C j ⨾ C ⨾ rp E j = rp C j ⨾ E ⨾ rp E j) ∧
    (rp E j ⨾ C ⨾ rp C j = rp E j ⨾ E ⨾ rp C j) ∧
    rp X n ⨾ X ⨾ rp X (2*j) ≤ rp X n ⨾ Y ⨾ rp X (2*j)
  four : ∀ q : ℕ, 2 ≤ q → ∀ t : ℕ,
    ∃ W : Word, 0 < W.length ∧ W.length ≤ q^(16*(t+1)) ∧
      ∀ (Q : Type) [Fintype Q], Fintype.card Q ≤ q → ∀ T : Tab Q, Strong T → EU T →
        RotorClass T t → Paper.OnRows T W
  five : ∀ (H : List Word) (n : ℕ),
    let e := Partition.roundWord H n
    (Partition.tape H n).length = (H.length+2)^n - 1 ∧
    Made H e ((H.length+2)^n) ∧
    ∀ (Q : Type) [Fintype Q], Fintype.card Q ≤ n → ∀ T : Tab Q, EU T →
      val T e = 0 ∨ ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ Fintype.card Q ∧
        ∃ (U : Matrix Q I ℕ) (V : Matrix I Q ℕ), Bits U ∧ Bits V ∧ val T e = U*V ∧
          ∀ g ∈ []::H, PermMat (V*val T g*U)
  six : ∀ (B : Word) (m : ℕ) (C : Cuts B m) (G : Word), 3 ≤ m →
    let n := m-2
    let H := C.family G
    let e := Partition.roundWord H n
    Made H e ((m.choose 2+3)^n) ∧
    ∀ (Q : Type) [Fintype Q], Fintype.card Q ≤ n → ∀ T : Tab Q, EU T →
      val T (e ++ copies (G ++ e) n.factorial) = val T e ∧
      val T (e ++ copies (B ++ e) n.factorial) = val T e

theorem frozen : Frozen where
  costs _ _ h := Paper.costs h
  one := Paper.one
  two := Paper.two
  three _ _ _ _ _ size onCycle := Boundary.lemma_three size onCycle
  four := Paper.four
  five := Partition.lemma_five
  six _ _ C G h := Partition.lemma_six C G h

end
end WSA
