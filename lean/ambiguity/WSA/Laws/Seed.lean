import WSA.Laws.Loops

/-! Encoding one positive inverse as a pair of distinct equal-length binary words. -/
namespace WSA
open ReversalCore Equiv Finset
open scoped Classical
noncomputable section

namespace Laws

variable {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
  {n b : ℕ}

def reindex (e : Q ≃ R) : alternatingGroup Q ≃* alternatingGroup R where
  toFun a := ⟨e.permCongr a.val,by
    rw [Perm.mem_alternatingGroup,Perm.sign_permCongr]
    exact Perm.mem_alternatingGroup.mp a.property⟩
  invFun a := ⟨e.symm.permCongr a.val,by
    rw [Perm.mem_alternatingGroup,Perm.sign_permCongr]
    exact Perm.mem_alternatingGroup.mp a.property⟩
  left_inv a := by ext; simp [permCongr_apply]
  right_inv a := by ext; simp [permCongr_apply]
  map_mul' a c := by ext; simp [permCongr_apply]

def frame (u : Word) (x : Bool) : Word := [x,x] ++ u ++ [!x,!x]

def sandwich (u : Word) : Code where
  word := frame u
  len := u.length+4
  same x := by simp [frame]
  diff := by simp [frame]

def Ready (A : Code) (n b : ℕ) : Prop :=
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q], Fintype.card Q ≤ n → b < Fintype.card Q →
  ∀ T : Bool → Perm Q, alternatingGroup Q ≤ reach T → A.law T

theorem inverse_law (T : Bool → Perm Q) (w : List Letter)
    (ok : eval (markLetters T) w = (markLetters T zeros)⁻¹) :
    (sandwich (w.flatMap loop)).law T := by
  let π := (alternatingGroup Q).subtype
  have f := congrArg π ok
  rw [eval_map,map_inv] at f
  have v : eval T (w.flatMap loop) = (eval T [false,false])⁻¹ := by
    rw [eval_flat]
    exact f
  change eval T ([false,false] ++ w.flatMap loop ++ [true,true]) =
    eval T ([true,true] ++ w.flatMap loop ++ [false,false])
  simp only [eval_cat,v,mul_inv_cancel,one_mul,inv_mul_cancel_right]

theorem from_inverse (w : List Letter)
    (h : ∀ (Q : Type) [Fintype Q] [DecidableEq Q], Fintype.card Q ≤ n → b < Fintype.card Q →
      ∀ a : Letter → alternatingGroup Q, Subgroup.closure (Set.range a) = ⊤ →
        eval a w = (a zeros)⁻¹) :
    ∃ C : Code, C.len ≤ w.length*4+4 ∧ Ready C n b := by
  refine ⟨sandwich (w.flatMap loop),Nat.add_le_add_right (flat_size loop loop_len w) _,?_⟩
  intro Q _ _ cap big T gen
  exact inverse_law T w (h Q cap big (markLetters T) (loop_generates gen))

end Laws

end
end WSA
