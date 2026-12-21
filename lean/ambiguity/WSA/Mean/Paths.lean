import WSA.Mean.Simple

/-! Simple-path sums, products of edge entries and determinants on the complementary vertices. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Mean

variable {Q : Type} [Fintype Q] [DecidableEq Q] {i j : Q} {xs : List Q}

theorem all_paths :
    xs ∈ simplePaths (Fintype.card Q) i j ↔ Clean i j xs := by
  rw [mem_simplePaths]
  exact ⟨And.right,fun c => ⟨c.2.2.length_le_card,c⟩⟩

theorem path_sum (i : Q) (j : Rest i) (n : ℕ) (f : List Q → ℚ) :
    ∑ xs ∈ simplePaths (n+1) i j.val, f xs =
      ∑ k : Rest i, ∑ ys ∈ simplePaths n k j, f (prefixVertex i ys) := by
  rw [simplePaths,dif_neg j.property,sum_biUnion]
  · apply sum_congr rfl
    intro k _
    exact sum_image (prefix_inj i).injOn
  · intro k _ l _ ne
    apply disjoint_left.mpr
    intro x h g
    obtain ⟨a,u,rfl⟩ := mem_image.mp h
    obtain ⟨b,v,e⟩ := mem_image.mp g
    have := prefix_inj i e
    subst b
    exact ne (Option.some.inj (((mem_simplePaths.mp u).2.1).symm.trans (mem_simplePaths.mp v).2.1))

def pathWeight (M : Matrix Q Q ℚ) : List Q → ℚ
  | [] => 1
  | [_] => 1
  | i::j::t => M i j * pathWeight M (j::t)

omit [Fintype Q] [DecidableEq Q] in
theorem map_weight (M : Matrix Q Q ℚ) (i : Q) (t : List (Rest i)) :
    pathWeight M (t.map Subtype.val) = pathWeight (remove M i) t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      simp only [List.map_cons,pathWeight,remove,Matrix.submatrix_apply] at ih ⊢
      rw [ih]

omit [Fintype Q] [DecidableEq Q] in
theorem prefix_weight (M : Matrix Q Q ℚ) (i : Q) (k : Rest i) (t : List (Rest i))
    (h : t.head? = some k) :
    pathWeight M (prefixVertex i t) = M i k.val * pathWeight (remove M i) t := by
  cases t with
  | nil => simp at h
  | cons a t =>
    have e : a = k := Option.some.inj h
    subst a
    rw [← map_weight]
    rfl

abbrev Unused (xs : List Q) := {x : Q // x ∉ xs}

def remainder (M : Matrix Q Q ℚ) (xs : List Q) : ℚ :=
  ((1-M).submatrix (fun i : Unused xs => i.val) (fun i : Unused xs => i.val)).det

def unusedEquiv (i : Q) (t : List (Rest i)) :
    Unused t ≃ Unused (prefixVertex i t) where
  toFun x := ⟨x.val.val,by
    simp only [prefixVertex,List.mem_cons,List.mem_map,not_or]
    exact ⟨x.val.property,fun ⟨y,h,e⟩ => x.property ((Subtype.ext e : y = x.val) ▸ h)⟩⟩
  invFun x := ⟨⟨x.val,fun e => x.property (List.mem_cons.mpr (.inl e))⟩,fun h =>
    x.property (List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,h,rfl⟩)))⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem remainder_prefix (M : Matrix Q Q ℚ) (i : Q) (t : List (Rest i)) :
    remainder M (prefixVertex i t) = remainder (remove M i) t := by
  rw [remainder,remainder,← remove_sub,← Matrix.det_submatrix_equiv_self (unusedEquiv i t)]
  rfl

theorem remainder_one (M : Matrix Q Q ℚ) (i : Q) :
    remainder M [i] = (remove (1-M) i).det := by
  let e : Rest i ≃ Unused [i] :=
    Equiv.subtypeEquivRight (fun _ => by simp)
  rw [remainder,← Matrix.det_submatrix_equiv_self e]
  rfl

end Mean

end
end WSA
