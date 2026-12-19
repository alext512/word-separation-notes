import Gap.Cells
import Gap.Completion

/-! A tick advances the local clock before an optional report.
The two tests at the ends of an advance exclude both competing waits. -/
namespace WordSeparation.Gap.Scheme
open scoped Classical
noncomputable section

variable (M : Scheme) {c d f : Cell} {u : Option ℕ} {a j : ℕ}

def tick (c : Cell) : Cell := (c.1,(c.2+1)%M.mu c.1)

theorem tick_mem (h : c ∈ M.cells) : M.tick c ∈ M.cells :=
  M.mem.mpr ⟨(M.mem.mp h).1,Nat.mod_lt _ (M.positive _)⟩

theorem tick_inj (h : c ∈ M.cells) (k : d ∈ M.cells) (e : M.tick c = M.tick d) : c = d := by
  obtain ⟨j,r⟩ := c
  obtain ⟨z,t⟩ := d
  obtain ⟨eq,a⟩ := Prod.mk.inj e
  change j=z at eq
  subst z
  have b : r ≡ t [MOD M.mu j] := Nat.ModEq.add_right_cancel' 1 a
  change r % M.mu j = t % M.mu j at b
  rw [Nat.mod_eq_of_lt (M.mem.mp h).2,Nat.mod_eq_of_lt (M.mem.mp k).2] at b
  exact Prod.ext rfl b

def wants (j : ℕ) (u : Option ℕ) := ∃ a, u = some a ∧ M.S.pattern[j]? = some a
def forces (j : ℕ) (u : Option ℕ) := ∃ a, u = some a ∧ M.S.guard j a

theorem wants_lt (h : M.wants j u) : j < M.size := by
  obtain ⟨_,_,p⟩ := h
  exact (List.getElem?_eq_some_iff.mp p).choose

theorem guard_left (h : M.wants j u) : M.forces j u := by
  obtain ⟨a,rfl,e⟩ := h
  exact ⟨a,rfl,M.S.ahead e⟩

theorem guard_right (h : M.wants j u) : M.forces (j+1) u := by
  obtain ⟨a,rfl,e⟩ := h
  exact ⟨a,rfl,M.S.behind e⟩

def advance (u : Option ℕ) (c d : Cell) :=
  M.wants c.1 u ∧ c.2 = M.target c.1 ∧ d = (c.1+1,0)

def waitAt (u : Option ℕ) (c d : Cell) :=
  0 < c.1 ∧ c.1 < M.size ∧ ¬M.forces c.1 u ∧ d = c

def localMove (u : Option ℕ) (c d : Cell) := M.advance u c d ∨ M.waitAt u c d

theorem arrival (h : c ∈ M.cells) (v : M.localMove u c d) : d ∈ M.cells ∧ 0 < d.1 := by
  rcases v with ⟨g,_,rfl⟩|⟨p,_,_,rfl⟩
  · exact ⟨M.mem.mpr ⟨M.wants_lt g,M.positive _⟩,Nat.succ_pos _⟩
  exact ⟨h,p⟩

theorem departure (v : M.localMove u c d) : c.1 < M.size := by
  rcases v with g|g
  · exact M.wants_lt g.1
  exact g.2.1

theorem destination (v : M.localMove u c d) (w : M.localMove u c f) : d=f := by
  rcases v with a|a <;> rcases w with b|b
  · exact a.2.2.trans b.2.2.symm
  · exact False.elim (b.2.2.1 (M.guard_left a.1))
  · exact False.elim (a.2.2.1 (M.guard_left b.1))
  exact a.2.2.2.trans b.2.2.2.symm

theorem no_clash (a : M.advance u c f) (b : M.waitAt u d f) : False := by
  have e := (b.2.2.2.symm.trans a.2.2)
  apply b.2.2.1
  rw [e]
  exact M.guard_right a.1

theorem origin (v : M.localMove u c f) (w : M.localMove u d f) : c=d := by
  rcases v with a|a <;> rcases w with b|b
  · have eq := Nat.succ.inj (Prod.mk.inj (a.2.2.symm.trans b.2.2)).1
    exact Prod.ext eq (by rw [a.2.1,b.2.1,eq])
  · exact False.elim (M.no_clash a b)
  · exact False.elim (M.no_clash b a)
  exact a.2.2.2.symm.trans b.2.2.2

def legal (u : Option ℕ) (c d : Cell) := c ∈ M.cells ∧ M.localMove u (M.tick c) d

theorem partial_move (u : Option ℕ) : Moves M.cells (M.legal u) where
  dom h := h.1
  ran h := (M.arrival (M.tick_mem h.1) h.2).1
  deterministic h g := M.destination h.2 g.2
  injective h g := M.tick_inj h.1 g.1 (M.origin h.2 g.2)

def perm (u : Option ℕ) := Classical.choose (complete_moves (M.partial_move u))

theorem perm_mem (c : Cell) (u : Option ℕ) : M.perm u c ∈ M.cells ↔ c ∈ M.cells :=
  stays (Classical.choose_spec (complete_moves (M.partial_move u))).1 c

theorem routed (v : M.legal u c d) : M.perm u c = d :=
  (Classical.choose_spec (complete_moves (M.partial_move u))).2 _ _ v

end
end WordSeparation.Gap.Scheme
