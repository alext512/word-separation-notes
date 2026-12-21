import WSA.Gaps
import WSA.Partition.Support

/-! Full partition rank for compressed gaps and the zero-one condition on every product. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Partition

open ReversalCore

variable {Q I : Type} [Fintype Q] [Fintype I] {U : Matrix Q I ℕ} {V : Matrix I Q ℕ}
    {T : Tab Q} {e g : Word} {G : List Word} {M : Mat I}

omit [Fintype Q] in
theorem sandwich (U : Matrix Q I ℕ) (V : Matrix I Q ℕ) (M : Mat I) :
    width (U*M*V) ≤ width M := by
  obtain ⟨J,f,eq,X,Y,rfl⟩ := factor M
  rw [← eq, ← Matrix.mul_assoc, Matrix.mul_assoc (U*X) Y V]
  exact width_mul _ _

theorem compressed (factorization : val T e = U*V) (eq : Fintype.card I = width (val T e))
    (level : width (val T e) ≤ width (val T (line e G))) (m : g ∈ G) :
    width (V*val T g*U) = Fintype.card I := by
  apply le_antisymm (width_le _)
  have low := eq.le.trans (level.trans (width_subword T (line_contains e m)))
  rw [val_append,val_append,factorization] at low
  apply le_trans _ (sandwich U V _)
  simpa only [Matrix.mul_assoc] using low

theorem product (h : val T e = U*V) (L : List Word) :
    U * (L.map fun w => V * val T w * U).prod * V = val T (line e L) := by
  induction L with
  | nil => simp [line,h]
  | cons g L ih =>
    rw [line, val_append, val_append, h, ← ih]
    simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc]

theorem all_products (eu : EU T) (h : val T e = U*V) (eq : Fintype.card I = width (val T e))
    (L : List Word) : Bits (L.map fun w => V * val T w * U).prod := by
  have a : Used U V := used (by rw [← h,eq])
  apply a.inner
  rw [product h]
  exact eu _

theorem forced (b : ∀ n : ℕ, Bits (M^n)) (s : width M = Fintype.card I) : PermMat M := by
  have bits : Bits M := by simpa using b 1
  obtain ⟨f, hf⟩ := permutation bits s.ge
  apply Full.perm _ b
  constructor
  · intro i
    exact WSA.sum_pos.mpr ⟨f i, by rw [hf]; decide⟩
  · intro j
    obtain ⟨i,rfl⟩ := f.surjective j
    exact WSA.sum_pos.mpr ⟨i, by rw [hf]; decide⟩

theorem plateau (eu : EU T) (h : val T e = U*V) (eq : Fintype.card I = width (val T e))
    (level : width (val T e) ≤ width (val T (line e G))) (m : g ∈ G) :
    PermMat (V*val T g*U) := by
  apply forced _ (compressed h eq level m)
  intro n
  simpa using all_products eu h eq (List.replicate n g)

end Partition

end
end WSA
