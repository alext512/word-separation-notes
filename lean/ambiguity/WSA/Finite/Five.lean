import WSA.Finite.Ends
import Mathlib.Data.Fintype.Pigeonhole
import WSA.Finite.Rank
import WSA.Partition.RealRank

/-! The directed five-cut examples on three states cannot give strict inclusion. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace FiveCuts

variable {Q : Type} {T : Tab Q} {x y : Q} {u v w e g : Word} {H L : List Word}

variable [Fintype Q] {B G : Word}

theorem skips {m : ℕ} (C : Cuts B m) (G : Word) (size : Fintype.card Q < m) :
    Covered T B (C.family G ++ [[]]) := by
  intro i j p
  have a (k : Fin m) : ∃ v, Path T (C.pre k) i v ∧ Path T (C.post k) v j := by
    have d := p
    rw [← C.split k,path_append] at d
    exact d
  choose z t r using a
  obtain ⟨k,l,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt z (by simpa using size)
  have f (k l : Fin m) (u : k < l) (d : z k = z l) :
      ∃ g ∈ C.family G ++ [[]], Path T g i j := by
    refine ⟨C.skip k l,List.mem_append_left _ (C.mem_family.mpr (.inr ⟨k,l,u,rfl⟩)),?_⟩
    exact path_join (t k) (by rw [d]; exact r l : Path T (C.post l) (z k) j)
  rcases lt_or_gt_of_ne ne with d|d
  · exact f k l d e
  · exact f l k d e.symm

theorem same_component (h : FiniteTable.Within T) (size : Fintype.card Q ≤ 3)
    (a : AgreeEU 3 u v) : LocalLE T u v := by
  apply local_of_scc
  intro i
  apply le_of_eq
  apply a.paths ((card_inside _).trans size)
  intro w x y
  exact (inside_val_le T _ _ _ _).trans (h w x.val y.val (y.property.2.trans x.property.1))

/-- The non-strict comparison observed in both five-cut experiments holds on all
locally unique tables of at most three states, regardless of the binary data. -/
theorem equal (C : Cuts B 5) (G : Word) (size : Fintype.card Q ≤ 3) (h : FiniteTable.Within T) :
    let E := Partition.roundWord (C.family G) 3
    let X := choice 3 E G
    let Y := choice 3 E B
    Path T (directed 3 X X) = Path T (directed 3 X Y) := by
  let E := Partition.roundWord (C.family G) 3
  have a : AgreeEU 3 (choice 3 E G) (choice 3 E B) := by
    intro R _ s U u
    obtain ⟨l,r⟩ := (Partition.lemma_six C G (by decide)).2 R s U u
    exact l.trans r.symm
  have d : E = three (C.family G ++ [[]]) := by
    simp only [E,show 3 = Nat.succ (Nat.succ (Nat.succ 0)) from rfl,Partition.next]
    rfl
  refine le_antisymm ((same_component h size a).directed size) ?_
  apply surround
  have loc := same_component h size a.symm
  rw [d] at loc
  change Path T (choice 3 E G ++ choice 3 E B ++ choice 3 E G) ≤
    Path T (choice 3 E G ++ choice 3 E G ++ choice 3 E G)
  rw [d]
  exact sandwich size (skips C G (by omega)) (by simp [Cuts.family]) loc

end FiveCuts

end
end WSA
