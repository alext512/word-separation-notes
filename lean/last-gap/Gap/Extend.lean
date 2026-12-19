import Gap.Ready

/-! Extension by a real report, including untracked descriptors.
At times with no report the live internal paths merely tick. -/
namespace WordSeparation.Gap.Scheme
open GapCore GapCore.Probes
open scoped Classical
noncomputable section

variable (M : Scheme) {w : List ℕ} {t : ℕ} {c d : Cell}

theorem respond (h : M.reacts w t) :
    M.arrived t (w++[t]) d ↔
      M.ok w ∧ M.advance (M.filtered (lab M.p t)) (M.place t w) d := by
  have en := (M.end_snoc w t).mpr h
  have eq : M.place t (w++[t]) = ((M.view w).length+1,0) := by
    simp [place,M.view_snoc,h]
  rw [arrived,eq,show ((M.view w).length+1,0) = d ↔ d = ((M.view w).length+1,0) from eq_comm]
  unfold ok advance
  rw [M.begin_snoc,M.view_snoc,if_pos h,M.pending_snoc]
  have pre : M.labels (M.view w++[t]) <+: M.S.pattern ↔
      M.labels (M.view w) <+: M.S.pattern ∧
        M.wants (M.place t w).1 (M.filtered (lab M.p t)) := by
    rw [M.wants_filtered,labels,List.map_append,List.map_singleton,prefix_letter,List.length_map]
    rfl
  rw [pre]
  simp only [h,en,or_true,and_true,implies_true,true_and,place]
  exact ⟨fun ⟨⟨a,⟨b,e⟩,f,g⟩,j⟩ => ⟨⟨a,b,f⟩,e,g,j⟩,
    fun ⟨⟨a,b,f⟩,e,g,j⟩ => ⟨⟨a,⟨b,e⟩,f,g⟩,j⟩⟩

theorem ignore_report (h : ¬M.reacts w t) :
    M.arrived t (w++[t]) d ↔
      M.ok w ∧ M.waitAt (M.filtered (lab M.p t)) (M.place t w) d := by
  have eq : M.place t (w++[t]) = M.place t w := by simp [place,M.view_snoc,h]
  rw [arrived,eq,M.end_snoc,ok,M.begin_snoc,M.view_snoc,if_neg h]
  constructor
  · rintro ⟨⟨⟨a,b⟩,f,g⟩,e,rfl⟩
    have old : M.ok w := ⟨a,f,g⟩
    exact ⟨old,M.begins_positive a (b.resolve_right h),
      lt_of_le_of_ne (M.len_ok old) (fun u => h (e u)),
      fun x => h ((M.reacts_iff old t).mpr x),rfl⟩
  rintro ⟨old,p,l,_,rfl⟩
  have n : w ≠ [] := by
    rintro rfl
    exact Nat.lt_irrefl 0 p
  exact ⟨⟨⟨old.1,.inl n⟩,old.2⟩,fun e => False.elim (Nat.ne_of_lt l e),rfl⟩

theorem extend (w : List ℕ) (t : ℕ) (d : Cell) :
    M.arrived t (w++[t]) d ↔
      M.ok w ∧ M.localMove (M.filtered (lab M.p t)) (M.place t w) d := by
  by_cases h : M.reacts w t
  · rw [M.respond h,localMove]
    exact ⟨fun ⟨x,y⟩ => ⟨x,.inl y⟩,fun ⟨x,y⟩ =>
      ⟨x,y.resolve_right (fun v => v.2.2.1 ((M.reacts_iff x t).mp h))⟩⟩
  rw [M.ignore_report h,localMove]
  exact ⟨fun ⟨x,y⟩ => ⟨x,.inr y⟩,fun ⟨x,y⟩ =>
    ⟨x,y.resolve_left (fun v => h ((M.reacts_iff x t).mpr (M.guard_left v.1)))⟩⟩

theorem precursor (u : Option ℕ) (c : Cell) (b : ∀ i ∈ w, i < t) :
    M.ok w ∧ M.localMove u (M.place t w) (M.perm u c) ↔
      M.active (t-1) w c ∧ M.legal u c (M.perm u c) := by
  rw [← M.tick_place b]
  constructor
  · rintro ⟨h,v⟩
    have e := (M.perm u).injective (M.routed (show M.legal u (M.place (t-1) w) (M.perm u c)
      from ⟨M.place_in _ h,v⟩))
    subst c
    exact ⟨⟨h,M.departure v,rfl⟩,M.place_in _ h,v⟩
  rintro ⟨⟨h,_,rfl⟩,_,v⟩
  exact ⟨h,v⟩

theorem grow (c : Cell) (b : ∀ i ∈ w, i < t) :
    let u := M.filtered (lab M.p t)
    M.arrived t (w++[t]) (M.perm u c) ↔ M.active (t-1) w c ∧ M.legal u c (M.perm u c) := by
  dsimp only
  rw [M.extend,M.precursor _ _ b]

theorem quiet (b : ∀ i ∈ w, i < t) (h : M.perm none c ≠ source) :
    M.active t w (M.perm none c) ↔ M.active (t-1) w c ∧ M.legal none c (M.perm none c) := by
  rw [← M.precursor _ _ b]
  constructor
  · rintro ⟨a,l,e⟩
    have n : w ≠ [] := by
      rintro rfl
      exact h ((M.active_nil _ _).mp ⟨a,l,e⟩).symm
    exact ⟨a,.inr ⟨M.begins_positive a.1 n,l,by simp [forces],e.symm⟩⟩
  rintro ⟨a,v|v⟩
  · exact False.elim (by simp [advance,wants] at v)
  exact ⟨a,v.2.1,v.2.2.2.symm⟩

end
end WordSeparation.Gap.Scheme
