import WSA.Variation.Survival

/-! A common factor for all tables of order at most q without a restriction on state names. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Labelled
variable {Q Z : Type} {q t : ℕ} {u : Word}

abbrev Index (q : ℕ) := Σ n : Fin (q+1), Tab (Fin n.val)

def times (q : ℕ) := 3*q^2+1

theorem count (q : ℕ) : Fintype.card (Index q) < 2^(times q) := by
  have b (n : Fin (q+1)) : Fintype.card (Tab (Fin n.val)) ≤ 2^(2*q^2) := by
    simp only [Tab,RelationTable,Fintype.card_fun,Fintype.card_bool,Fintype.card_prop,
      Fintype.card_fin,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have h : n.val ≤ q := Nat.le_of_lt_succ n.isLt
    nlinarith
  unfold Index
  rw [Fintype.card_sigma]
  refine lt_of_le_of_lt (Finset.sum_le_sum (fun n _ => b n)) ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  calc
    (q+1)*2^(2*q^2) ≤ 2^q * 2^(2*q^2) := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self)
    _ = 2^(q+2*q^2) := (pow_add _ _ _).symm
    _ < 2^(times q) := Nat.pow_lt_pow_right (by decide) (by unfold times; nlinarith)

def rename (T : Tab Q) (e : Q ≃ Z) : Tab Z := fun b i j => T b (e.symm i) (e.symm j)

theorem path (T : Tab Q) (e : Q ≃ Z) (u : Word) (i j : Q) :
    Path (rename T e) u (e i) (e j) ↔ Path T u i j := by
  induction u generalizing i with
  | nil => simp
  | cons b u ih =>
    rw [path_cons,path_cons]
    constructor
    · rintro ⟨z,m,g⟩
      obtain ⟨k,rfl⟩ := e.surjective z
      exact ⟨k,by simpa [rename] using m,(ih k).mp g⟩
    · rintro ⟨k,m,g⟩
      exact ⟨e k,by simpa [rename] using m,(ih k).mpr g⟩

theorem row (T : Tab Q) (e : Q ≃ Z) (u : Word) (i : Q) :
    RowLive (rename T e) u (e i) ↔ RowLive T u i := by
  constructor
  · rintro ⟨z,m⟩
    obtain ⟨j,rfl⟩ := e.surjective z
    exact ⟨j,(path T e u i j).mp m⟩
  · rintro ⟨j,m⟩
    exact ⟨e j,(path T e u i j).mpr m⟩

theorem lasts (T : Tab Q) (e : Q ≃ Z) : Lasts (rename T e) = Lasts T := by
  funext w
  apply propext
  constructor
  · intro h i m v
    exact (row T e _ i).mp (h (e i) ((row T e _ i).mpr m) v)
  · intro h z
    obtain ⟨i,rfl⟩ := e.surjective z
    exact fun m v => (row T e _ i).mpr (h i ((row T e _ i).mp m) v)

def eligible (D : Draw Word) (T : Tab Q) := D.avg (missed (Lasts T)) ≤ 1/2

theorem all_tables (q : ℕ) (D : Draw Word) :
    ∃ w, (trials D (times q)).Gets w ∧
      ∀ (Q : Type) [Fintype Q], Fintype.card Q ≤ q → ∀ T : Tab Q, eligible D T → Lasts T w := by
  let ok (a : Index q) (w : Word) := eligible D a.2 → Lasts a.2 w
  have h (a : Index q) : D.avg (missed (ok a)) ≤ 1/2 := by
    by_cases g : eligible D a.2
    · have r : ok a = Lasts a.2 := by funext w; simp [ok,g]
      rw [r]
      exact g
    · apply Draw.avg_le
      intro v _
      simp [missed,ok,g]
  obtain ⟨w,d,l⟩ := choose_all ok (fun _ u _ z f g => (f g).factor u z) h (count q)
  refine ⟨w,d,fun Q _ b T a => ?_⟩
  let e := Fintype.equivFin Q
  have k := l ⟨⟨Fintype.card Q,Nat.lt_succ_of_le b⟩,rename T e⟩
  change eligible D (rename T e) → Lasts (rename T e) w at k
  unfold eligible at k
  rw [lasts] at k
  exact k a

theorem eligible_rotor [Fintype Q] (hq : 2 ≤ q) (ht : t ≤ q) (size : Fintype.card Q ≤ q)
    {T : Tab Q} (s : RotorClass T t) (e : EU T) (st : Strong T) :
    eligible (Rotation.attempt q t) T := by
  obtain ⟨f,s,p⟩ := s
  obtain ⟨r,w⟩ := integral_weight hq ht size s p e st
  refine le_trans (Draw.avg_mono _ ?_) (Rotation.half hq w e size s p)
  intro v _
  unfold Rotation.failure missed
  by_cases a : Settled T r q v
  · simp [a,a.lasts s w size]
  · rw [if_neg a]
    split <;> norm_num

end Labelled

end
end WSA
