import WSA.Variation.Act

/-! Canonical orbit representatives, including one prescribed orbit for normalization. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {Q : Type} {T : Tab Q} {f : Equiv.Perm Q} {x y : Q} {q t : ℕ}

theorem orbit_self (f : Equiv.Perm Q) (x : Q) : x ∈ orbit f x := ⟨0,rfl⟩

def leader (f : Equiv.Perm Q) (x : Q) := Classical.choose
  (show ∃ y, y ∈ orbit f x from ⟨x,orbit_self f x⟩)

theorem leader_mem (f : Equiv.Perm Q) (x : Q) : leader f x ∈ orbit f x :=
  Classical.choose_spec (show ∃ y, y ∈ orbit f x from ⟨x,orbit_self f x⟩)

variable [Fintype Q]

theorem orbit_next (f : Equiv.Perm Q) (x : Q) : orbit f (f x) = orbit f x := by
  ext y
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨n+1,rfl⟩
  · rintro ⟨n,rfl⟩
    refine ⟨n+Function.minimalPeriod f x-1,?_⟩
    rw [← Function.iterate_succ_apply,show (n+Function.minimalPeriod f x-1).succ = n+Function.minimalPeriod f x by
      have := period_pos f x; omega,
      Function.iterate_add_minimalPeriod_eq]

theorem leader_next (f : Equiv.Perm Q) (x : Q) : leader f (f x) = leader f x := by
  unfold leader
  congr 1
  funext y
  rw [orbit_next]

theorem leader_eq (h : y ∈ orbit f x) : leader f y = leader f x := by
  obtain ⟨n,rfl⟩ := h
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',leader_next,ih]

theorem leader_id (f : Equiv.Perm Q) (x : Q) : leader f (leader f x) = leader f x :=
  leader_eq (leader_mem f x)

theorem orbit_eq (h : y ∈ orbit f x) : orbit f y = orbit f x := by
  obtain ⟨n,rfl⟩ := h
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',orbit_next,ih]

theorem leader_iff (f : Equiv.Perm Q) (x y : Q) : leader f y = leader f x ↔ y ∈ orbit f x := by
  refine ⟨fun h => ?_,leader_eq⟩
  have g : orbit f y = orbit f x := by
    rw [← orbit_eq (leader_mem f y),h,orbit_eq (leader_mem f x)]
  rw [← g]
  exact orbit_self _ _

theorem drift_fixed (s : Spins T f) (size : Fintype.card Q ≤ q) (x : Col Q) :
    Fixed f (driftMean T q x) := by
  intro i
  rw [s.mean size,s.mean size,Function.minimalPeriod_apply (f.injective.mem_periodicPts i)]
  have g (a : ℕ) : act T [true] x (f^[a+Function.minimalPeriod f i] i) =
      act T [true] x (f^[a] i) := by rw [Function.iterate_add_minimalPeriod_eq]
  have z := Rotation.sum_shift (f := fun a => act T [true] x (f^[a] i)) g 1
  simpa only [Nat.one_add,Function.iterate_succ_apply] using
    congrArg (fun z : ℚ => z / (Function.minimalPeriod f i : ℚ)) z

structure Marking (f : Equiv.Perm Q) where
  reps : Finset Q
  root : reps
  canon : ∀ i ∈ reps, leader f i = i
  fixed : ∀ i, leader f i ∉ reps → f i = i

def Marking.marked (M : Marking f) := {i | leader f i ∈ M.reps}

omit [Fintype Q] in
theorem Marking.contains (M : Marking f) (i : M.reps) : i.val ∈ M.marked := by
  change leader f i.val ∈ M.reps
  rw [M.canon _ i.property]
  exact i.property

theorem Marking.exists [Nonempty Q] (h : PrimeCycles f t) :
    ∃ M : Marking f, M.reps.card ≤ t+1 := by
  obtain ⟨r⟩ := (inferInstance : Nonempty Q)
  obtain ⟨S,le,m⟩ := h.2
  let L := (insert r S).image (leader f)
  have root : leader f r ∈ L := Finset.mem_image.mpr ⟨r,by simp,rfl⟩
  have a : ∀ i ∈ L, leader f i = i := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
    exact leader_id _ _
  have g : ∀ i, leader f i ∉ L → f i = i := by
    intro i n
    by_contra e
    obtain ⟨j,l,v⟩ := m i e
    exact n (Finset.mem_image.mpr ⟨j,Finset.mem_insert_of_mem l,(leader_eq v).symm⟩)
  refine ⟨⟨L,⟨_,root⟩,a,g⟩,?_⟩
  exact Finset.card_image_le.trans
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ le))

end
end WSA
