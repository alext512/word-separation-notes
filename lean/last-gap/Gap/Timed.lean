import Gap.Scheme

/-! The tests already in range on a retained prefix. A new retained
letter triggers exactly the test, if any, at the present clock. -/
namespace WordSeparation.Gap.Scheme
open GapCore GapCore.Probes
open scoped Classical
noncomputable section

def lastTime (z : List ℕ) := (z[z.length-1]?).getD 0

@[simp] theorem last_snoc (z : List ℕ) (t : ℕ) : lastTime (z++[t]) = t := by
  rw [lastTime,List.length_append,List.length_singleton,Nat.add_sub_cancel,
    List.getElem?_append_right le_rfl]
  simp

theorem last_in {z : List ℕ} (p : 0 < z.length) : lastTime z ∈ z := by
  rw [lastTime,List.getElem?_eq_getElem (by omega)]
  exact List.getElem_mem _

def pending (M : Scheme) (z : List ℕ) :=
  ∀ i ∈ M.S.indices, M.S.pos i + 1 < z.length → ∃ x y,
    z[M.S.pos i]? = some x ∧ z[M.S.pos i + 1]? = some y ∧ check M.g M.q i x y

variable (M : Scheme) {z : List ℕ}

theorem pending_end (h : z.length = M.size) :
    M.pending z ↔ Tests (listed M.S.indices) (check M.g M.q) M.S.pos z :=
  ⟨fun f i p => f i p (by rw [h]; exact M.S.edge _ p),fun f i p _ => f i p⟩

@[simp] theorem pending_nil : M.pending [] := by simp [pending]

theorem pending_snoc (z : List ℕ) (t : ℕ) :
    M.pending (z++[t]) ↔ M.pending z ∧
      (t-lastTime z) % M.mu z.length = M.target z.length := by
  rw [test_iff]
  constructor
  · intro h
    constructor
    · intro i p l
      obtain ⟨x,y,a,b,c⟩ := h i p (by simp; omega)
      rw [List.getElem?_append_left (by omega)] at a
      rw [List.getElem?_append_left l] at b
      exact ⟨x,y,a,b,c⟩
    rintro i ⟨mem,e⟩
    obtain ⟨x,y,a,b,c⟩ := h i mem (by simp; omega)
    rw [List.getElem?_append_left (by omega)] at a
    rw [e,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero] at b
    have d : lastTime z = x := by rw [lastTime,← e,Nat.add_sub_cancel,a]; rfl
    rw [d,Option.some.inj b]
    exact c
  rintro ⟨h,f⟩ i p l
  rw [List.length_append,List.length_singleton] at l
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with e|lt
  · refine ⟨lastTime z,t,?_,?_,f i ⟨p,e⟩⟩
    · rw [List.getElem?_append_left (by omega),lastTime,← e,Nat.add_sub_cancel,
        List.getElem?_eq_getElem (by omega)]
      rfl
    rw [e,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  obtain ⟨x,y,a,b,c⟩ := h i p lt
  exact ⟨x,y,by rw [List.getElem?_append_left (by omega),a],
    by rw [List.getElem?_append_left lt,b],c⟩

end
end WordSeparation.Gap.Scheme
