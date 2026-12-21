import WSA.Finite.Normalized

/-! Split the two signature calculations into groups of eight inputs for kernel reduction. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace FiniteTable
open FiniteRelation

def line8 (f : Grid → ℕ) (a b : Row) :=
  positive (rowList.map fun c => f (a,b,c))

theorem split8 (f : Grid → ℕ) (a : Row) : chunk f a = rowList.flatMap (line8 f a) := by
  have t (L : List Row) : positive ((L.flatMap
      fun b => rowList.map fun c => (a,b,c)).map f) = L.flatMap (line8 f a) := by
    induction L with
    | nil => rfl
    | cons b L ih =>
      unfold positive at *
      rw [List.flatMap_cons,List.map_append,List.filter_append,ih,List.flatMap_cons,
        List.map_map]
      rfl
  exact t _

theorem unroll (f : Row → List ℕ) : rowList.flatMap f =
    f (true,true,true) ++ f (true,true,false) ++ f (true,false,true) ++ f (true,false,false) ++
    f (false,true,true) ++ f (false,true,false) ++ f (false,false,true) ++ f (false,false,false) ++
    [] := by
  have t : rowList = [(true,true,true),(true,true,false),(true,false,true),(true,false,false),
      (false,true,true),(false,true,false),(false,false,true),(false,false,false)] := by rfl
  rw [t]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_assoc]

end FiniteTable

end
end WSA
