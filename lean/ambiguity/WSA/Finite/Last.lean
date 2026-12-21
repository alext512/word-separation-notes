import WSA.Finite.Sample7

/-! One explicit six-state table needs all 78 turns of the prescribed draw sequence. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Sample

def finish : Test := packet090Data[9]

theorem finish_mem : finish.subject ∈ collection7 := by
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨finish,List.getElem_mem (show 9 < packet090Data.length by decide),rfl⟩

theorem finish_safe : finish.Safe := (Test.safe_iff finish).mp (by decide +kernel)

def almost := word (exponents.take 77)

theorem pre : finish.liftRow 8 almost = 2 := by
  have t := finish_safe
  rw [almost,← Test.run_eq t.cycle t.step (by decide +kernel : 8 ∈ finish.basis)]
  decide +kernel

theorem fails : ¬ DetOn finish.table almost := by
  let i : Fin finish.n := ⟨3,by decide⟩
  let j : Fin finish.n := ⟨1,by decide⟩
  have k : 2^i.val = 8 := rfl
  have live : RowLive finish.table almost i := by
    refine ⟨j,?_⟩
    rw [← Test.point finish_safe.size,k,pre]
    exact (bit_atom 1 1).mpr rfl
  intro d
  obtain ⟨a,p⟩ := d.lasts i live [true]
  rw [← Test.point finish_safe.size,k,Test.lift_cat,pre,Test.lift_bit] at p
  exact no_bit _ (show bit 0 a.val from p)

theorem first (k : ℕ) (u : k < 78) : ¬ DetOn finish.table (word (exponents.take k)) := by
  intro h
  obtain ⟨_,s,e,_⟩ := collection7_ok.valid _ finish_mem
  apply fails
  apply Lasts.detOn _ s e
  have t := h.lasts.factor [] (word ((exponents.take 77).drop k))
  have sub : (exponents.take 77).take k = exponents.take k := by
    rw [List.take_take,min_eq_left (by omega)]
  simp only [List.nil_append] at t
  rw [← sub,word,word,← List.flatMap_append,List.take_append_drop] at t
  exact t

end Sample

end
end WSA
