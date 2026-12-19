import Gap.Trace
import Gap.Timed
import Gap.Moves

/-! A possible live suffix has the specified descriptor prefix and has
passed exactly the tests currently in range. Completion requires an advance. -/
namespace WordSeparation.Gap.Scheme
open GapCore GapCore.Probes
open scoped Classical
noncomputable section

variable (M : Scheme) {w z : List ℕ} {a t j : ℕ} {c : Cell}

theorem prefix_letter (x y : List ℕ) (a : ℕ) :
    x++[a] <+: y ↔ x <+: y ∧ y[x.length]? = some a := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simp
    | cons b y => simp [eq_comm]
  | cons b x ih =>
    cases y with
    | nil => simp
    | cons d y => simp [ih,and_assoc]

def filtered (a : ℕ) : Option ℕ := if a ∈ M.S.alphabet then some a else none

theorem wants_filtered (a j : ℕ) : M.wants j (M.filtered a) ↔ M.S.pattern[j]? = some a := by
  unfold filtered
  by_cases h : a ∈ M.S.alphabet
  · simp [wants,h]
  have no : M.S.pattern[j]? ≠ some a := fun e => h (M.S.covered (M.S.ahead e))
  simp [wants,h,no]

theorem forces_filtered (a j : ℕ) : M.forces j (M.filtered a) ↔ M.S.guard j a := by
  unfold filtered
  by_cases h : a ∈ M.S.alphabet
  · simp [forces,h]
  have no : ¬ M.S.guard j a := fun e => h (M.S.covered e)
  simp [forces,h,no]

def ok (w : List ℕ) := M.begins w ∧ M.labels (M.view w) <+: M.S.pattern ∧ M.pending (M.view w)

def place (t : ℕ) (w : List ℕ) : Cell :=
  ((M.view w).length, (t-lastTime (M.view w)) % M.mu (M.view w).length)

def active (t : ℕ) (w : List ℕ) (c : Cell) :=
  M.ok w ∧ (M.view w).length < M.size ∧ M.place t w = c

def arrived (t : ℕ) (w : List ℕ) (c : Cell) :=
  M.ok w ∧ ((M.view w).length = M.size → M.endsOn w) ∧ M.place t w = c

theorem len_ok (h : M.ok w) : (M.view w).length ≤ M.size := by
  simpa only [labels,List.length_map] using h.2.1.length_le

theorem place_in (t : ℕ) (h : M.ok w) : M.place t w ∈ M.cells :=
  M.mem.mpr ⟨M.len_ok h,Nat.mod_lt _ (M.positive _)⟩

theorem at_sink (t : ℕ) (w : List ℕ) : M.arrived t w M.sink ↔ M.accept w := by
  rw [accept_iff]
  constructor
  · rintro ⟨a,b,c⟩
    have e : (M.view w).length = M.size := congrArg Prod.fst c
    exact ⟨a.1,b e,a.2.1.eq_of_length (by rw [labels,List.length_map]; exact e),
      (M.pending_end e).mp a.2.2⟩
  rintro ⟨a,b,d,f⟩
  have l : (M.view w).length = M.size := by rw [size,← d,labels,List.length_map]
  have v : M.ok w := ⟨a,by rw [d]; exact List.prefix_rfl,(M.pending_end l).mpr f⟩
  exact ⟨v,fun _ => b,M.at_end (M.place_in t v) l⟩

theorem before_sink (t : ℕ) (w : List ℕ) (h : c ≠ M.sink) :
    M.arrived t w c ↔ M.active t w c := by
  constructor
  · rintro ⟨u,_,rfl⟩
    exact ⟨u,lt_of_le_of_ne (M.len_ok u) (fun d => h (M.at_end (M.place_in t u) d)),rfl⟩
  rintro ⟨u,l,rfl⟩
  exact ⟨u,fun d => False.elim (Nat.ne_of_lt l d),rfl⟩

theorem away (h : M.active t w c) : c ≠ M.sink := by
  have p := h.2.1
  intro eq
  exact Nat.ne_of_lt p (congrArg Prod.fst (h.2.2.trans eq))

@[simp] theorem active_nil (t : ℕ) (c : Cell) : M.active t [] c ↔ source = c := by
  simp [active,ok,place,labels,mu,source,Nat.mod_one,M.size_pos]

theorem active_source (h : M.active t w source) : w = [] := by
  by_contra n
  exact (Nat.ne_of_gt (M.begins_positive h.1.1 n)) (congrArg Prod.fst h.2.2)

theorem reacts_iff (h : M.ok w) (t : ℕ) :
    M.reacts w t ↔ M.forces (M.view w).length (M.filtered (lab M.p t)) := by
  rw [M.forces_filtered]
  apply M.S.decide_change
  have eq := List.prefix_iff_eq_take.mp h.2.1
  rw [← M.view_lab]
  rw [show (M.view w).length = (M.labels (M.view w)).length by simp [labels]]
  exact eq

theorem tick_place (b : ∀ i ∈ w, i < t) : M.tick (M.place (t-1) w) = M.place t w := by
  refine Prod.ext rfl ?_
  change (((t-1-lastTime (M.view w))%M.mu (M.view w).length)+1) % M.mu (M.view w).length =
    (t-lastTime (M.view w)) % M.mu (M.view w).length
  by_cases h : 0 < (M.view w).length
  · have u := b _ (M.view_old w (last_in h))
    rw [Nat.mod_add_mod,show t-1-lastTime (M.view w)+1=t-lastTime (M.view w) by omega]
  rw [show (M.view w).length=0 by omega,mu,M.zero_spec]
  simp [Nat.mod_one]

end
end WordSeparation.Gap.Scheme
