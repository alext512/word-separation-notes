import WSA.Finite.Around

/-! Bring a cyclic occurrence to the front by a reversible rotation of the working sites. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace FiniteMask
open Finset

variable {q a x : ℕ} {S R : Finset ℕ}

def cyclicMasks (q : ℕ) :=
  (range q).powerset.filter (fun S => Around q (readMask q S))

theorem mem_cyclicMasks :
    S ∈ cyclicMasks q ↔ S ⊆ range q ∧ Around q (readMask q S) := by
  rw [cyclicMasks,mem_filter,mem_powerset]

theorem cyclic_card (q : ℕ) : (cyclicMasks q).card = cycleCount q := by
  have t : cycles q = (cyclicMasks q).image (readMask q) := by
    ext w
    rw [mem_cycles,mem_image]
    constructor
    · intro p
      obtain ⟨S,h,rfl⟩ := readMask_surj p.1
      exact ⟨S,mem_cyclicMasks.mpr ⟨h,p⟩,rfl⟩
    · rintro ⟨S,h,rfl⟩
      exact (mem_cyclicMasks.mp h).2
  rw [cycleCount,t]
  symm
  exact card_image_of_injOn fun _ u _ v =>
    readMask_inj (mem_cyclicMasks.mp u).1 (mem_cyclicMasks.mp v).1

theorem cyclic_read (h : x < q)
    (b : a+x < (readMask q S ++ (readMask q S).take 5).length) :
    (readMask q S ++ (readMask q S).take 5)[a+x] =
    decide (spin q a x ∈ S) := by
  by_cases e : q ≤ a+x
  · rw [List.getElem_append_right (by rw [readMask_len]; exact e),
      List.getElem_take,readMask_get]
    simp only [spin,if_neg (not_le.mpr h),Nat.add_comm x a,if_pos e,readMask_len]
  · rw [List.getElem_append_left (by rw [readMask_len]; omega),readMask_get,
      spin_up (by omega),Nat.add_comm x a]

theorem window (size : 6 ≤ q)
    (w : Occurs (readMask q S ++ (readMask q S).take 5)) :
    ∃ a < q, ∀ x < 6, spin q a x ∈ S ↔ x ∈ flag 0 := by
  obtain ⟨a,e⟩ := w
  have l := congrArg List.length e
  have g : stripes.length = 6 := rfl
  rw [List.length_take,List.length_drop,List.length_append,List.length_take,readMask_len,g] at l
  refine ⟨a,by omega,fun x u => ?_⟩
  have t := List.getElem_of_eq e (i := x) (by rwa [e,g])
  rw [List.getElem_take,List.getElem_drop,cyclic_read (by omega),stripe 0,zero_add] at t
  exact decide_eq_decide.mp t

theorem rotates (size : 12 ≤ q) (e : a ≤ q)
    (g : ∀ i, rotor e i ∈ S ↔ i ∈ R) :
    Route (binaryTable q) q ↑R ↑S ∧ Route (binaryTable q) q ↑S ↑R := by
  have r := table_rotor (by omega : 0 < q)
  have c := closed_table (q := q) (by omega)
  refine ⟨⟨zeros a,c.word _,Tight.by_perm (rotor e) (r.rigid e) g⟩,
    zeros (q-a),c.word _,Tight.by_perm (rotor e).symm (r.rigid (Nat.sub_le _ _)) ?_⟩
  intro i
  simpa only [Finset.mem_coe,apply_symm_apply] using (g ((rotor e).symm i)).symm

theorem linearize (size : 12 ≤ q) (h : S ∈ cyclicMasks q) :
    ∃ R : Finset ℕ, Good q R ∧ R.card = S.card ∧
      Route (binaryTable q) q ↑R ↑S ∧ Route (binaryTable q) q ↑S ↑R := by
  obtain ⟨u,_,l,r,w⟩ := mem_cyclicMasks.mp h
  rw [readMask_ones u] at l r
  obtain ⟨a,p,f⟩ := window (by omega : 6 ≤ q) w
  let R := S.map (rotor p.le).symm.toEmbedding
  have rel (i) : rotor p.le i ∈ S ↔ i ∈ R := by
    unfold R
    rw [mem_map]
    constructor
    · intro y
      exact ⟨_,y,(rotor p.le).symm_apply_apply i⟩
    · rintro ⟨j,hj,rfl⟩
      simpa only [coe_toEmbedding,apply_symm_apply] using hj
  have card : R.card = S.card := card_map _
  refine ⟨R,⟨⟨?_,by omega,0,by omega,?_⟩,by omega,by omega⟩,card,rotates size p.le rel⟩
  · intro i m
    by_contra! hi
    have g := mem_range.mp (u ((rel i).mpr m))
    rw [rotor_apply,spin_large hi] at g
    omega
  · intro i m
    exact (rel i).symm.trans (f i (by unfold Away at m; omega))

end FiniteMask

end
end WSA
