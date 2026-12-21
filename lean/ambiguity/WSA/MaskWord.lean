import WSA.Enumeration

/-! Identifying mₖ with the literal word count, including boundary occurrences. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {S R : Finset ℕ} {a i k : ℕ} {w : Word}

def readMask (k : ℕ) (S : Finset ℕ) : Word :=
  (List.range k).map (fun i => decide (i ∈ S))

@[simp] theorem readMask_len (k : ℕ) (S : Finset ℕ) : (readMask k S).length = k := by
  simp [readMask]

theorem readMask_get (h : i < (readMask k S).length) :
    (readMask k S)[i] = decide (i ∈ S) := by simp [readMask]

theorem readMask_ones (g : S ⊆ Finset.range k) : (readMask k S).count true = S.card := by
  rw [readMask,List.count_eq_countP,List.countP_map,List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext i
  simp only [List.mem_toFinset,List.mem_filter,List.mem_range,Function.comp_apply]
  have r (m : i ∈ S) : i < k := Finset.mem_range.mp (g m)
  simp [and_iff_right_of_imp r]

theorem readMask_inj (g : S ⊆ Finset.range k) (p : R ⊆ Finset.range k)
    (e : readMask k S = readMask k R) : S = R := by
  ext i
  by_cases h : i < k
  · have t := List.getElem_of_eq e (i := i) (by simpa using h)
    rw [readMask_get,readMask_get] at t
    simpa using t
  · exact iff_of_false (fun m => h (Finset.mem_range.mp (g m)))
      (fun m => h (Finset.mem_range.mp (p m)))

theorem readMask_surj (h : w.length = k) :
    ∃ S, S ⊆ Finset.range k ∧ readMask k S = w := by
  let S := (Finset.range k).filter (fun i => w[i]? = some true)
  refine ⟨S,Finset.filter_subset _ _,List.ext_getElem (by simp [h]) ?_⟩
  intro i hi hj
  rw [readMask_get]
  have m : i < k := by omega
  simp [S,m,List.getElem?_eq_getElem hj]

def stripes : Word := [true,false,true,false,true,false]

theorem stripe (a i : ℕ) (h : i < stripes.length) :
    stripes[i] = decide (a+i ∈ flag a) := by
  have t : i < 6 := h
  interval_cases i <;> simp [stripes,flag]

theorem mask_window (l : a+6 ≤ k) :
    ((readMask k S).drop a).take 6 = stripes ↔
      ∀ x, ¬ Away a x → (x ∈ S ↔ x ∈ flag a) := by
  have len : (((readMask k S).drop a).take 6).length = 6 := by
    simp only [List.length_take,List.length_drop,readMask_len]
    omega
  constructor
  · intro e x hx
    unfold Away at hx
    let i := x-a
    have r : i < 6 := by unfold i; omega
    have t := List.getElem_of_eq e (i := i) (by rwa [len])
    rw [List.getElem_take,List.getElem_drop,readMask_get,stripe a,
      show a+i=x by unfold i; omega] at t
    simpa using t
  · intro b
    refine List.ext_getElem len ?_
    intro i hi hj
    have p : i < 6 := hj
    rw [List.getElem_take,List.getElem_drop,readMask_get,stripe a]
    simp only [decide_eq_decide]
    exact b _ (by unfold Away; omega)

def PatternWord (k : ℕ) (w : Word) : Prop :=
  w.length = k ∧ 6 ≤ w.count true ∧ w.count true+6 ≤ k ∧
  ∃ a, a+6 ≤ k ∧ (w.drop a).take 6 = [true,false,true,false,true,false]

theorem pattern_iff (g : S ⊆ Finset.range k) : PatternWord k (readMask k S) ↔ Good k S := by
  unfold PatternWord
  rw [readMask_len,readMask_ones g]
  constructor
  · rintro ⟨_,u,v,a,l,e⟩
    exact ⟨⟨fun _ m => Finset.mem_range.mp (g m),by omega,a,l,(mask_window l).mp e⟩,u,v⟩
  · intro m
    obtain ⟨a,l,e⟩ := m.marked
    exact ⟨rfl,m.lo,m.hi,a,l,(mask_window l).mpr e⟩

theorem literal_masks (k : ℕ) :
    ∃ M : Finset Word, M.card = mCount k ∧ ∀ w, w ∈ M ↔ PatternWord k w := by
  refine ⟨(masks k).image (readMask k),?_,fun w => ?_⟩
  · apply Finset.card_image_of_injOn
    intro S h R j
    exact readMask_inj (mem_masks.mp h).inside.subset (mem_masks.mp j).inside.subset
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨S,h,rfl⟩
      have g := mem_masks.mp h
      exact (pattern_iff g.inside.subset).mpr g
    · intro p
      obtain ⟨S,g,rfl⟩ := readMask_surj p.1
      exact ⟨S,mem_masks.mpr ((pattern_iff g).mp p),rfl⟩

end
end WSA
