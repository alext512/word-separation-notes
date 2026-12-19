import Gap.Compress

/-! The two guard conditions on every prescribed move. -/
namespace WordSeparation.Gap.Probe.Plan
open GapCore GapCore.Probes
variable {A : Type} [DecidableEq A] (S : Plan A)
    {w : List A} {a : A} {j : Nat}

def state (w : List A) := (machine A).read (machine A).init w

def changes (w : List A) (a : A) := (machine A).change (listed S.probes) (state w) a
def guard (j : Nat) (a : A) := S.changes (S.pattern.take j) a

theorem decide_change (agree : (machine A).profile (listed S.probes) w = S.pattern.take j)
    (a : A) : S.changes w a ↔ S.guard j a := by
  have eq := (machine A).final_agree (R:=listed S.probes) (S:=listed S.probes)
    (fun _ m => m) w
  rw [agree] at eq
  exact (machine A).change_iff eq a

theorem ahead (h : S.pattern[j]? = some a) : S.guard j a := by
  let M := machine A
  let R := listed S.probes
  have m : (machine A).profile R S.pattern = S.pattern := S.fixed
  have lt : j < (M.profile R S.pattern).length := by
    rw [show M.profile R S.pattern = S.pattern from m]
    exact (List.getElem?_eq_some_iff.mp h).choose
  obtain ⟨i,kept,rank⟩ := M.slot_exists lt
  have eq := M.profile_take R S.pattern i
  have lab := M.profile_value kept
  rw [rank,show M.profile R S.pattern = S.pattern from m] at eq lab
  obtain ⟨b,hb,hit⟩ := kept
  have same := Option.some.inj (h.symm.trans (lab.trans hb))
  subst b
  exact (S.decide_change eq.symm _).mp hit

theorem behind (h : S.pattern[j]? = some a) : S.guard (j+1) a := by
  have f := S.ahead h
  obtain ⟨p,hp,ne⟩ := f
  refine ⟨p,hp,?_⟩
  have v : S.pattern.take (j+1) = S.pattern.take j ++ [a] := by
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp h
    rw [List.take_succ_eq_append_getElem lt,eq]
  rw [v,state,(machine A).read_append]
  intro stuck
  exact ne (injective p a _ _ stuck)

theorem covered (h : S.guard j a) : a ∈ S.alphabet := S.covers _ _ h

end WordSeparation.Gap.Probe.Plan
