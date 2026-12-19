import Gap.Scheme

/-! The retained times, the starts and ends of an interval, and
the state change when a new report arrives. -/
namespace WordSeparation.Gap.Scheme
open GapCore GapCore.Probes
open scoped Classical
noncomputable section

variable (M : Scheme) {w : List ℕ} {t : ℕ}

abbrev labels (w : List ℕ) := w.map (lab M.p)
abbrev kept (w : List ℕ) := (Probe.machine ℕ).Kept (listed M.S.probes) (M.labels w)
def view (w : List ℕ) := (Probe.machine ℕ).trace (listed M.S.probes) (lab M.p) w
def reacts (w : List ℕ) (t : ℕ) := M.S.changes (M.labels w) (lab M.p t)
def begins (w : List ℕ) := w ≠ [] → M.kept w 0
def endsOn (w : List ℕ) := M.kept w (w.length-1)

@[simp] theorem view_nil : M.view [] = [] := rfl
@[simp] theorem begins_nil : M.begins [] := fun h => False.elim (h rfl)

theorem view_lab (w : List ℕ) :
    M.labels (M.view w) = (Probe.machine ℕ).profile (listed M.S.probes) (M.labels w) :=
  (Probe.machine ℕ).profile_map _ _ _

theorem view_snoc (w : List ℕ) (t : ℕ) :
    M.view (w++[t]) = if M.reacts w t then M.view w ++ [t] else M.view w := by
  let A := Probe.machine ℕ
  let R := listed M.S.probes
  have e := A.from_append R (lab M.p) A.init w [t]
  rw [A.from_cons] at e
  by_cases h : M.reacts w t
  · rw [if_pos h]
    rw [if_pos (show A.change R (A.read A.init (w.map (lab M.p))) (lab M.p t) from h)] at e
    exact e
  rw [if_neg h]
  rw [if_neg (show ¬A.change R (A.read A.init (w.map (lab M.p))) (lab M.p t) from h),
    A.from_nil,List.append_nil] at e
  exact e

theorem view_old (w : List ℕ) {y : ℕ} (m : y ∈ M.view w) : y ∈ w := by
  induction w using List.reverseRecOn with
  | nil => simp at m
  | append_singleton w a ih =>
    rw [view_snoc] at m
    apply List.mem_append.mpr
    split at m
    · exact (List.mem_append.mp m).imp ih id
    exact .inl (ih m)

theorem begins_positive (h : M.begins w) (n : w ≠ []) : 0 < (M.view w).length := by
  have k := (Probe.machine ℕ).rank_lt (h n)
  rw [(Probe.machine ℕ).rank_zero,← M.view_lab] at k
  simpa [labels] using k

theorem end_snoc (w : List ℕ) (t : ℕ) : M.endsOn (w++[t]) ↔ M.reacts w t := by
  unfold endsOn kept labels
  rw [List.length_append,List.length_singleton,Nat.add_sub_cancel,List.map_append,List.map_singleton]
  let a := M.labels w
  have len : w.length = a.length := by simp [a,labels]
  change ((Probe.machine ℕ).Kept _ (a++[lab M.p t]) w.length) ↔ _
  rw [len,Probes.Kept,List.take_left,List.getElem?_append_right le_rfl]
  simp only [Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq]
  constructor
  · rintro ⟨_,rfl,u⟩
    exact u
  exact fun h => ⟨_,rfl,h⟩

theorem begin_snoc (w : List ℕ) (t : ℕ) :
    M.begins (w++[t]) ↔ M.begins w ∧ (w ≠ [] ∨ M.reacts w t) := by
  cases w with
  | nil =>
    have e : M.kept [t] 0 ↔ M.reacts [] t := M.end_snoc [] t
    simp [begins,e]
  | cons a w =>
    simp [begins,kept,labels,Probes.Kept]

theorem accept_iff (w : List ℕ) :
    M.accept w ↔ M.begins w ∧ M.endsOn w ∧ M.labels (M.view w) = M.S.pattern ∧
      Tests (listed M.S.indices) (check M.g M.q) M.S.pos (M.view w) := by
  rw [M.view_lab]
  have same : (M.labels w).length = w.length := List.length_map _
  change (((Probe.machine ℕ).Trimmed _ (M.labels w)) ∧ _ ∧ _) ↔ _
  rw [Probes.Trimmed,same]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    exact ⟨fun _ => a,b,c,d⟩
  rintro ⟨a,b,c,d⟩
  have n : w ≠ [] := by
    rintro rfl
    have := (Probe.machine ℕ).kept_lt b
    simp [labels] at this
  exact ⟨⟨a n,b⟩,c,d⟩

end
end WordSeparation.Gap.Scheme
