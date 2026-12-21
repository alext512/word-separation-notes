import WSA.Finite.Verify

/-! Check strong connectivity by finite growth of each singleton. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Sample.Test

variable {D : Test} {l : List ℕ}

def grow (D : Test) (s : ℕ) : ℕ → ℕ
  | 0 => s
  | k+1 =>
    let t := grow D s k
    (t ||| image t D.p) ||| image t D.b

def connected (D : Test) := every D.n fun i =>
  let t := D.grow (2^i) D.n
  every D.n fun j => t.testBit j

theorem reach (h : D.Sizes) (i j : Fin D.n) (k : ℕ) (u : bit (D.grow (2^i.val) k) j.val) :
    Reach D.table i j := by
  induction k generalizing j with
  | zero =>
    have t : i = j := Fin.ext ((bit_atom _ _).mp u)
    exact t ▸ Reach.refl i
  | succ k ih =>
    have a (b : Bool) (x : bit (image (D.grow (2^i.val) k) (D.letter b)) j.val) :
        Reach D.table i j := by
      obtain ⟨z,p,q⟩ := (single h _ _ _).mp x
      exact (ih z p).trans ⟨[b],by rwa [path_bit]⟩
    rw [grow,bit_or,bit_or] at u
    rcases u with (p|p)|p
    · exact ih _ p
    · exact a false p
    · exact a true p

theorem strong (h : D.Sizes) (v : D.connected = true) : Strong D.table := by
  simp only [connected,every_true] at v
  exact fun i j => reach h i j D.n (v i j)

end Sample.Test

end
end WSA
