import WSA.Components

/-! A finite check for uniqueness inside components using a nondecreasing labelling of the states. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace FiniteTable
open Finset
variable {Q : Type} {T : Tab Q} {x y : Q} {w : Word} {n : ℕ} {r : Q → Fin n}

def Rises (r : Q → Fin n) (X : Rel Q) := ∀ i j, X i j → r i ≤ r j

def level (r : Q → Fin n) (X : Rel Q) : Rel Q := fun i j => X i j ∧ r i = r j

def sameLevel (r : Q → Fin n) (T : Tab Q) : Tab Q := fun b => level r (T b)

theorem along (m : ∀ b, Rises r (T b)) (p : Reach T x y) : r x ≤ r y := by
  obtain ⟨v,h⟩ := p
  induction v generalizing x with
  | nil => exact le_of_eq (congrArg r h)
  | cons b v ih =>
    obtain ⟨i,a,s⟩ := h
    exact (m b x i a).trans (ih s)

theorem level_path (h : Path (sameLevel r T) w x y) : r x = r y ∧ Path T w x y := by
  induction w generalizing x with
  | nil => exact ⟨congrArg r h,h⟩
  | cons b w ih =>
    obtain ⟨i,⟨a,e⟩,s⟩ := h
    obtain ⟨f,t⟩ := ih s
    exact ⟨e.trans f,i,a,t⟩

variable [Fintype Q]

/-- Every path between mutually reachable vertices lies in their component. -/
def Within (T : Tab Q) := ∀ w i j, Reach T j i → val T w i j ≤ 1

theorem level_le (T : Tab Q) (r : Q → Fin n) (w : Word) (x y : Q) :
    val (sameLevel r T) w x y ≤ val T w x y := by
  induction w generalizing x with
  | nil => simp
  | cons b w ih =>
    rw [val_cons,val_cons,Matrix.mul_apply,Matrix.mul_apply]
    apply sum_le_sum
    intro i _
    apply Nat.mul_le_mul _ (ih i)
    simp only [indic_apply,sameLevel,level]
    split_ifs with a h <;> first | omega | exact (h a.1).elim

theorem level_return (m : ∀ b, Rises r (T b)) (h : r y ≤ r x) :
    val T w x y ≤ val (sameLevel r T) w x y := by
  induction w generalizing x with
  | nil => simp
  | cons b w ih =>
    rw [val_cons,val_cons,Matrix.mul_apply,Matrix.mul_apply]
    apply sum_le_sum
    intro i _
    by_cases a : T b x i
    · by_cases s : 0 < val T w i y
      · have d := m b x i a
        have v := along m (show Reach T i y from ⟨w,(support T w _ _).mp s⟩)
        have e := le_antisymm d (v.trans h)
        have t : sameLevel r T b x i := ⟨a,e⟩
        rw [indic_apply,indic_apply,if_pos a,if_pos t,one_mul,one_mul]
        exact ih (h.trans d)
      · rw [Nat.eq_zero_of_not_pos s,mul_zero]
        exact Nat.zero_le _
    · rw [indic_apply,if_neg a,zero_mul]
      exact Nat.zero_le _

def past (T : Tab Q) (i : Q) : Finset Q := univ.filter (fun j => Reach T j i)

theorem past_mem (T : Tab Q) (i j : Q) : i ∈ past T j ↔ Reach T i j := by simp [past]

theorem past_mono (h : Reach T x y) : past T x ⊆ past T y :=
  fun _ a => (past_mem _ _ _).mpr (((past_mem _ _ _).mp a).trans h)

def number (T : Tab Q) (i : Q) : Fin (Fintype.card Q) :=
  ⟨(past T i).card-1,by
    have := card_le_univ (past T i)
    have l := card_pos.mpr (show (past T i).Nonempty from
      ⟨i,(past_mem _ _ _).mpr (Reach.refl _)⟩)
    omega⟩

theorem number_mono (T : Tab Q) (b : Bool) : Rises (number T) (T b) := by
  intro i j h
  have v : Reach T i j := ⟨[b],by rwa [path_bit]⟩
  exact Nat.sub_le_sub_right (card_le_card (past_mono v)) _

theorem number_equal (p : Reach T x y) (e : number T x = number T y) : Reach T y x := by
  have a : 0 < (past T x).card :=
    card_pos.mpr ⟨x,(past_mem _ _ _).mpr (Reach.refl _)⟩
  have v := congrArg Fin.val e
  change (past T x).card-1 = (past T y).card-1 at v
  have d := eq_of_subset_of_card_le (past_mono p) (by omega)
  rw [← past_mem,d,past_mem]

theorem within_iff :
    Within T ↔ ∃ r : Q → Fin (Fintype.card Q), (∀ b, Rises r (T b)) ∧ EU (sameLevel r T) := by
  constructor
  · intro h
    refine ⟨number T,number_mono T,fun w i j => ?_⟩
    by_cases v : 0 < val (sameLevel (number T) T) w i j
    · obtain ⟨e,p⟩ := level_path ((support _ _ _ _).mp v)
      exact (level_le _ _ _ _ _).trans (h w i j (number_equal ⟨w,p⟩ e))
    · omega
  · rintro ⟨r,m,g⟩ w i j b
    exact (level_return m (along m b)).trans (g w i j)

theorem within_strong (h : Within T) (s : Strong T) : EU T :=
  fun w i j => h w i j (s _ _)

end FiniteTable

end
end WSA
