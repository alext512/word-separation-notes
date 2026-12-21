import WSA.Finite.Rows

/-! Relational semantics of finite sample masks. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Sample

structure Test where
  n : ℕ
  p : Lines
  b : Lines
  order : ℕ
  steps : ℕ
  active : ℕ
  basis : List ℕ
  keep : List ℕ

namespace Test
variable {D : Test} {s : ℕ} {u w : Word} {b : Bool}

def letter (D : Test) (b : Bool) := if b then D.b else D.p
def table (D : Test) : Tab (Fin D.n) :=
  fun b i j => bit (atRow (D.letter b) i.val) j.val

def Sizes (D : Test) := ∀ b, (D.letter b).length = D.n

def liftRow (D : Test) (s : ℕ) (u : Word) : ℕ :=
  u.foldl (fun t b => image t (D.letter b)) s

@[simp] theorem lift_nil : D.liftRow s [] = s := rfl
@[simp] theorem lift_bit : D.liftRow s [b] = image s (D.letter b) := rfl

theorem lift_cat (D : Test) (s : ℕ) (u w : Word) :
    D.liftRow s (u ++ w) = D.liftRow (D.liftRow s u) w := by
  simp only [liftRow,List.foldl_append]

theorem single (h : D.Sizes) (s : ℕ) (b : Bool) (j : Fin D.n) :
    bit (image s (D.letter b)) j.val ↔
      ∃ i : Fin D.n, bit s i.val ∧ D.table b i j := by
  rw [bit_image,h b]
  exact ⟨fun ⟨i,l,a,r⟩ => ⟨⟨i,l⟩,a,r⟩,fun ⟨i,a,r⟩ => ⟨i,i.isLt,a,r⟩⟩

theorem denotes (h : D.Sizes) (s : ℕ) (w : Word) (j : Fin D.n) :
    bit (D.liftRow s w) j.val ↔ ∃ i : Fin D.n, bit s i.val ∧ Path D.table w i j := by
  induction w generalizing s with
  | nil =>
    simp only [lift_nil,path_nil]
    exact ⟨fun a => ⟨j,a,rfl⟩,fun ⟨_,a,rfl⟩ => a⟩
  | cons b w ih =>
    rw [show b::w = [b]++w from rfl,lift_cat,lift_bit,ih,path_append,path_bit]
    constructor
    · rintro ⟨k,g,p⟩
      obtain ⟨i,a,t⟩ := (single h s b k).mp g
      exact ⟨i,a,k,t,p⟩
    · rintro ⟨i,a,k,t,p⟩
      exact ⟨k,(single h s b k).mpr ⟨i,a,t⟩,p⟩

theorem point (h : D.Sizes) (w : Word) (i j : Fin D.n) :
    bit (D.liftRow (2^i.val) w) j.val ↔ Path D.table w i j := by
  rw [denotes h]
  simp [bit_atom,← Fin.ext_iff]

end Test
end Sample

end
end WSA
