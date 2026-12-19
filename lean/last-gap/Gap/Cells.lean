import Gap.Scheme
import Mathlib.Data.Nat.ModEq

/-! The exact cell set, with no row paying for a timer twice. -/
namespace WordSeparation.Gap
open GapCore
open scoped Classical
noncomputable section

abbrev Cell := ℕ × ℕ
abbrev source : Cell := (0,0)

theorem shrink_list {A : Type} [DecidableEq A] (l : List A) : (uniq l).length ≤ l.length := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    rw [uniq,List.length_cons]
    split
    · omega
    rw [List.length_cons]
    omega

namespace Scheme
variable (M : Scheme) {c : Cell} {j r t k e : ℕ}

abbrev sink : Cell := (M.size,0)
def Inside (c : Cell) := c.1 ≤ M.size ∧ c.2 < M.mu c.1
def stripe (i : ℕ) := (List.range (M.q i)).map (Prod.mk (M.S.pos i+1))

def cells := uniq (((List.range (M.size+1)).map fun j => (j,0)) ++
    M.S.indices.flatMap M.stripe)

theorem nd : M.cells.Nodup := uniq_nodup _

theorem mem : c ∈ M.cells ↔ M.Inside c := by
  obtain ⟨j,r⟩ := c
  rw [cells,mem_uniq,List.mem_append]
  change _ ↔ j ≤ M.size ∧ r < M.mu j
  constructor
  · rintro (a|a)
    · obtain ⟨i,h,eq⟩ := List.mem_map.mp a
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨Nat.le_of_lt_succ (List.mem_range.mp h),M.positive _⟩
    obtain ⟨i,m,h⟩ := List.mem_flatMap.mp a
    obtain ⟨u,n,eq⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have d : M.Here (M.S.pos i+1) i := ⟨m,rfl⟩
    exact ⟨(M.internal d).2.le,by rw [mu,M.timer d]; exact List.mem_range.mp n⟩
  rintro ⟨l,g⟩
  by_cases a : ∃ i, M.Here j i
  · obtain ⟨i,f⟩ := a
    rw [mu,M.timer f] at g
    exact .inr (List.mem_flatMap.mpr ⟨i,f.1,List.mem_map.mpr
      ⟨r,List.mem_range.mpr g,by rw [f.2]⟩⟩)
  rw [mu,M.trivial a] at g
  have z : r < 1 := g
  exact .inl (List.mem_map.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le l),by simp [show r=0 by omega]⟩)

theorem size_pos : 0 < M.size := M.S.nonempty

theorem source_in : source ∈ M.cells := M.mem.mpr ⟨Nat.zero_le _,M.positive _⟩

theorem sink_in : M.sink ∈ M.cells := M.mem.mpr ⟨le_rfl,M.positive _⟩

theorem at_zero (h : c ∈ M.cells) (e : c.1 = 0) : c = source := by
  have t := (M.mem.mp h).2
  rw [e,mu,M.zero_spec] at t
  exact Prod.ext e (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ t))

theorem at_end (h : c ∈ M.cells) (e : c.1 = M.size) : c = M.sink := by
  have t := (M.mem.mp h).2
  rw [e,mu,M.end_spec] at t
  exact Prod.ext e (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ t))

theorem cells_bound (pe : 0 < e) (h : M.good k e) : M.cells.length ≤ 837*e^2 := by
  have grid : ∀ i ∈ M.S.indices, (M.stripe i).length ≤ 18*e := by
    intro i hi
    rw [stripe,List.length_map,List.length_range]
    have := h.2.2 i hi
    omega
  have edges := (Probe.flat_bound grid).trans (Nat.mul_le_mul_right _ h.1.1)
  have f : 2*e*(18*e)=36*e^2 := by rw [Nat.pow_two,show 36=2*18 by decide]; ac_rfl
  rw [f] at edges
  apply (shrink_list _).trans
  rw [List.length_append,List.length_map,List.length_range]
  have s : M.size ≤ 800*e^2 := h.1.2.1
  have t : 0 < e^2 := Nat.pow_pos pe
  omega

end Scheme
end
end WordSeparation.Gap
