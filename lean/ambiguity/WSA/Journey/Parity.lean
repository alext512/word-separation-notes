import WSA.Journey.Wiring
import WSA.Both
import WSA.Partition.RealRank

/-! The actual starting site and the two final sites before padding. The last swap always survives. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Journey

open Transport

variable {Q : Type} {T : Tab Q} {a b s : Q} {U V : Word} {n l q m L : ℕ} {P : Set Q}

theorem powers (h : Swap T U a b) (n : ℕ) :
    (n%2 = 0 → Single T (copies U n) a a ∧ Single T (copies U n) b b) ∧
    (n%2 = 1 → Swap T (copies U n) a b) := by
  induction n with
  | zero => exact ⟨fun _ => ⟨.nil _,.nil _⟩,fun e => by omega⟩
  | succ n ih =>
    rw [copies_succ]
    constructor
    · intro e
      have g := ih.2 (by omega)
      exact ⟨h.1.cat g.2,h.2.cat g.1⟩
    · intro e
      have g := ih.1 (by omega)
      exact ⟨h.1.cat g.2,h.2.cat g.1⟩

def startAt (n : ℕ) (a b : Q) : Q := if n%2=0 then a else b

theorem projection (h : Swap T U a b) (x : Single T V a a) (y : Dead T V b) (n : ℕ) :
    Single T (mid n U V) (startAt n a b) (startAt n a b) ∧
    Dead T (mid n U V) (startAt n b a) := by
  by_cases e : n%2 = 0
  · have g := (powers h n).1 e
    simp only [startAt,if_pos e]
    exact ⟨(g.1.cat x).cat g.1,(g.2.kill y).cat _⟩
  · have g := (powers h n).2 (by omega)
    simp only [startAt,if_neg e]
    exact ⟨(g.2.cat x).cat g.1,(g.1.kill y).cat _⟩

theorem endpoints (Z : Controls T a b n l) :
    Single T (backward n Z.U Z.V Z.U) (startAt n a b) b ∧
    Single T (backward n Z.U Z.V Z.V) (startAt n a b) a := by
  have h : Swap T Z.U a b := ⟨Z.ua,Z.ub⟩
  have g := h.mid n
  have f := (projection h Z.va Z.vb n).1
  have p := f.repeat (n^2)
  have parity : n^2%2 = n%2 := by
    rw [pow_two,Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one n with e|e <;> rw [e]
  by_cases e : n%2 = 0
  · have u := (powers g (n^2)).1 (parity.trans e)
    simp only [startAt,if_pos e] at p f ⊢
    exact ⟨(p.cat g.1).cat u.2,(p.cat f).cat u.1⟩
  · have u := (powers g (n^2)).2 (by omega)
    simp only [startAt,if_neg e] at p f ⊢
    exact ⟨(p.cat g.2).cat u.1,(p.cat f).cat u.2⟩

theorem both [Fintype Q] (Z : Controls T a b n l)
    (size : Fintype.card Q ≤ q) (rot : Rotates T) (len : expand n * l ≤ L) :
    ∃ v u, PairAt L v u ∧ Shared q v u ∧ n < min (p v u) (p u v) := by
  obtain ⟨left,right⟩ := endpoints Z
  have bound : (backward n Z.U Z.V Z.U).length ≤ L := by
    rw [len_backward n Z.bal.len]
    exact (Nat.mul_le_mul_left _ Z.len).trans len
  exact ⟨_,_,shared_pad size rot left right Z.ne.symm (Z.bal.backward n) bound Z.equal.backward⟩

theorem toggle (E : Eraser T s P m l) (room : 3 ≤ m) :
    Nonempty (Toggle T s P (m-2) (choiceCost m (m-2) l)) := by
  let e := Partition.roundWord (E.cuts.family E.G) (m-2)
  obtain ⟨build,h⟩ := Partition.lemma_six E.cuts E.G room
  have eq : AgreeEU (m-2) (choice (m-2) e E.G) (choice (m-2) e E.B) :=
    fun Q _ size T t => (h Q size T t).1.trans (h Q size T t).2.symm
  have fix (x : Q) (a : Single T E.G x x)
      (b : ∀ i j, i < j → Single T (E.cuts.skip i j) x x) : Single T e x x := by
    apply build.fixed
    intro w h
    rcases E.cuts.mem_family.mp h with rfl|⟨i,j,lt,rfl⟩
    · exact a
    · exact b i j lt
  have init := fix _ E.mate E.skips
  refine ⟨⟨_,_,(E.cuts.choice_cost E.same build).trans (choiceCost_mono _ _ E.len),
    E.same.choice _ e,eq,init.choice E.mate _,E.dead.choice init _,?_⟩⟩
  intro x hx
  obtain ⟨b,g,d⟩ := E.keep x hx
  have f := fix _ g d
  exact ⟨f.choice g _,f.choice b _⟩

end Journey

end
end WSA
