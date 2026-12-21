import WSA.Finite.Live

/-! Evaluate complete runs of the rotation letter by a verified period on the reachable rows. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Sample

def word (l : List ℕ) := l.flatMap turn

theorem word_length (l : List ℕ) : (word l).length = l.sum + l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [word,turn,List.flatMap_cons,List.length_append,List.length_replicate,
      List.length_singleton,List.length_nil,List.sum_cons,List.length_cons] at ih ⊢
    omega

def roll (s : ℕ) (A : Lines) : ℕ → ℕ
  | 0 => s
  | k+1 => image (roll s A k) A

namespace Test
variable {D : Test} {s : ℕ}

def Cycle (D : Test) := ∀ s ∈ D.basis, roll s D.p D.order = s

def run (D : Test) (s : ℕ) (l : List ℕ) :=
  l.foldl (fun u a => image (roll u D.p (a % D.order)) D.b) s

theorem roll_eq (D : Test) (s k : ℕ) :
    roll s D.p k = D.liftRow s (List.replicate k false) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [roll,ih,List.replicate_succ',lift_cat,lift_bit]
    rfl

theorem shorten (t : D.Cycle) (a : s ∈ D.basis) (k : ℕ) :
    roll s D.p (k % D.order) = roll s D.p k := by
  have v (n r : ℕ) : roll s D.p (D.order*n+r) = roll s D.p r := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,Nat.add_comm (D.order*n),Nat.add_assoc,roll_eq,
        List.replicate_add,lift_cat,← roll_eq D s D.order,t _ a,← roll_eq,ih]
  exact (v (k / D.order) (k % D.order)).symm.trans
    (congrArg (roll s D.p) (Nat.div_add_mod k D.order))

theorem run_eq (t : D.Cycle) (g : D.Closed D.basis) (a : s ∈ D.basis) (l : List ℕ) :
    D.run s l = D.liftRow s (word l) := by
  induction l generalizing s with
  | nil => rfl
  | cons k l ih =>
    change D.run (image (roll s D.p (k % D.order)) D.b) l = D.liftRow s (turn k ++ word l)
    rw [shorten t a,roll_eq,lift_cat]
    have v := ih (g.word (turn k) a)
    rw [turn,lift_cat,lift_bit] at v ⊢
    exact v

end Test
end Sample

end
end WSA
