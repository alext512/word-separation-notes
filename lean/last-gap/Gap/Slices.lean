import Finite.Gap
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Flatten

/-! Enumerate contiguous, nonempty intervals by their right ends. -/
namespace WordSeparation.Gap
open GapCore

variable {α : Type} {a : α} {x y : List α} {k : Nat}

def ends (x : List α) := (List.range x.length).map fun i => x.drop i

def slices (x : List α) := (List.range x.length).flatMap fun i => ends (x.take (i+1))

@[simp] theorem ends_length (x : List α) : (ends x).length = x.length := by simp [ends]

theorem slices_length (x : List α) : (slices x).length ≤ x.length ^ 2 := by
  let f := fun i : Nat => ends (x.take (i+1))
  have h (t : List Nat) : (t.flatMap f).length ≤ t.length*x.length := by
    induction t with
    | nil => simp
    | cons i t ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (by simp [f]; omega)
  simpa only [slices,f,Nat.pow_two,List.length_range] using h (List.range x.length)

theorem mem_ends : y ∈ ends x ↔ y ≠ [] ∧ y <:+ x := by
  constructor
  · intro h
    obtain ⟨i,m,e⟩ := List.mem_map.mp h
    have d := List.mem_range.mp m
    subst y
    refine ⟨?_,x.take i,List.take_append_drop _ _⟩
    intro eq
    have l := congrArg List.length eq
    rw [List.length_drop,List.length_nil] at l
    omega
  · rintro ⟨n,l,rfl⟩
    have p := List.length_pos_iff.mpr n
    exact List.mem_map.mpr ⟨l.length,List.mem_range.mpr (by simp [p]),List.drop_left⟩

theorem mem_slices : y ∈ slices x ↔ y ≠ [] ∧ y <:+: x := by
  constructor
  · intro h
    obtain ⟨i,_,e⟩ := List.mem_flatMap.mp h
    obtain ⟨n,l,eq⟩ := mem_ends.mp e
    exact ⟨n,l,x.drop (i+1),by rw [eq,List.take_append_drop]⟩
  · rintro ⟨n,l,r,rfl⟩
    have p := List.length_pos_iff.mpr n
    refine List.mem_flatMap.mpr ⟨(l++y).length-1,List.mem_range.mpr ?_,mem_ends.mpr ⟨n,l,?_⟩⟩
    · simp only [List.length_append]; omega
    rw [Nat.sub_add_cancel (by simp; omega : 1 ≤ (l++y).length),List.take_left]

@[simp] theorem slices_nil : slices ([] : List α) = [] := rfl

theorem slices_snoc (x : List α) (a : α) : slices (x++[a]) = slices x ++ ends (x++[a]) := by
  unfold slices
  rw [List.length_append,List.length_singleton,List.range_succ,List.flatMap_append,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.take_of_length_le (by simp : (x++[a]).length ≤ x.length+1)]
  congr 1
  apply List.flatMap_congr
  intro i m
  rw [List.take_append_of_le_length (List.mem_range.mp m)]

theorem ends_cons (a : α) (x : List α) : ends (a::x) = (a::x) :: ends x := by
  unfold ends
  rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def]

theorem ends_nodup (x : List α) : (ends x).Nodup := by
  induction x with
  | nil => simp [ends]
  | cons a x ih =>
    rw [ends_cons,List.nodup_cons]
    refine ⟨fun m => ?_,ih⟩
    have h := (mem_ends.mp m).2.length_le
    simp at h
    omega

theorem slices_nodup (x : List α) (d : x.Nodup) : (slices x).Nodup := by
  induction x using List.reverseRecOn with
  | nil => simp
  | append_singleton x a ih =>
    rw [slices_snoc]
    have no : a ∉ x := fun m => List.disjoint_of_nodup_append d m List.mem_cons_self
    refine List.nodup_append.mpr ⟨ih (d.of_append_left),ends_nodup _,?_⟩
    intro u old new
    obtain ⟨n,l,f⟩ := mem_ends.mp new
    have last : a ∈ u := by
      have g := congrArg List.reverse f
      cases h : u.reverse with
      | nil => exact False.elim (n (by simpa using congrArg List.reverse h))
      | cons b v =>
        rw [List.reverse_append,List.reverse_append,h,List.reverse_singleton] at g
        have u : b = a := (List.cons.inj g).1
        subst b
        exact List.mem_reverse.mp (by rw [h]; simp)
    exact no ((mem_slices.mp old).2.mem last)

end WordSeparation.Gap
