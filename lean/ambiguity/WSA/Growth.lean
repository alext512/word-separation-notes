import WSA.Costs
import Mathlib.Tactic.Positivity

/-! A return with two paths or a polynomial bound, proved by counting first exits. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {Q : Type} [Fintype Q] {T : Tab Q} {A : ReversalCore.NFA Q} {i j x y : Q}
  {u v w : Word} {B d : ℕ}

def future (T : Tab Q) (i : Q) : Finset Q := Finset.univ.filter (Reach T i)

theorem mem_future : j ∈ future T i ↔ Reach T i j := by simp [future]

theorem future_lt (a : Reach T i j) (b : ¬ Reach T j i) :
    (future T j).card < (future T i).card := by
  apply Finset.card_lt_card
  constructor
  · intro x r
    exact mem_future.mpr (a.trans (mem_future.mp r))
  · intro s
    exact b (mem_future.mp (s (mem_future.mpr (Reach.refl i))))

/-- Only the runs which have not yet left the initial component at the cut. -/
def stay (T : Tab Q) (i j : Q) (u v : Word) : ℕ :=
  ∑ x, (if Reach T x i then val T u i x else 0) * val T v x j

theorem stay_nil (T : Tab Q) (i j : Q) (w : Word) :
    stay T i j [] w = val T w i j := by
  unfold stay
  rw [Finset.sum_eq_single i]
  · simp [Matrix.one_apply,Reach.refl]
  · intro x _ ne
    simp [Matrix.one_apply,Ne.symm ne]
  · simp

theorem stay_step (u v : Word) (b : Bool)
    (one : ∀ w x, Reach T x i → val T w i x ≤ 1)
    (exit : ∀ y, Reach T i y → ¬ Reach T y i → val T v y j ≤ B) :
    stay T i j u (b::v) ≤ stay T i j (u++[b]) v + Fintype.card Q * (Fintype.card Q * B) := by
  let P (x : Q) := if Reach T x i then val T u i x else 0
  have p (x) : P x ≤ val T u i x := by unfold P; split <;> omega
  have m (x) : P x ≤ 1 := by unfold P; split; exact one _ _ ‹_›; omega
  have e (y : Q) :
      ∑ x, P x * (indic (T b) x y * val T v y j) ≤
        (if Reach T y i then val T (u++[b]) i y else 0) * val T v y j + Fintype.card Q * B := by
    by_cases h : Reach T y i
    · rw [if_pos h,val_append,val_bit,Matrix.mul_apply,Finset.sum_mul]
      refine le_trans ?_ (Nat.le_add_right _ _)
      apply Finset.sum_le_sum
      intro x _
      rw [mul_assoc]
      exact Nat.mul_le_mul_right _ (p x)
    · rw [if_neg h,zero_mul,zero_add]
      refine le_trans (b := ∑ _ : Q, B) ?_ (by simp)
      apply Finset.sum_le_sum
      intro x _
      by_cases z : P x = 0
      · simp [z]
      by_cases a : T b x y
      · have r : Reach T i y :=
          ⟨u++[b],path_join ((support _ _ _ _).mp (lt_of_lt_of_le (Nat.pos_of_ne_zero z) (p x)))
            (by rw [path_bit]; exact a)⟩
        rw [indic_apply,if_pos a,one_mul]
        exact (Nat.mul_le_mul (m x) (exit y r h)).trans (one_mul _).le
      · simp [a]
  unfold stay
  simp only [val_cons,Matrix.mul_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun y _ => e y)

theorem stay_bound (u v : Word)
    (one : ∀ w x, Reach T x i → val T w i x ≤ 1)
    (exit : ∀ z : Word, z.length ≤ v.length → ∀ y, Reach T i y → ¬ Reach T y i → val T z y j ≤ B) :
    stay T i j u v ≤ 1 + v.length * (Fintype.card Q * (Fintype.card Q * B)) := by
  induction v generalizing u with
  | nil =>
    simp [stay,Matrix.one_apply]
    split <;> first | exact one _ _ ‹_› | omega
  | cons b v ih =>
    have t := stay_step (i := i) (j := j) u v b one (exit v (by simp))
    have z := ih (u++[b]) (fun w h => exit w (by simp; omega))
    rw [List.length_cons,Nat.succ_mul,← Nat.add_assoc]
    exact t.trans (Nat.add_le_add_right z _)

def Quiet (A : ReversalCore.NFA Q) :=
  ∀ i ∈ Useful A, ∀ w x, Reach A.table x i → val A.table w i x ≤ 1

def scale (N d n : ℕ) := (N*N+1)^d * (n+1)^d

theorem scale_step (N d n : ℕ) :
    1+n*(N*(N*scale N d n)) ≤ scale N (d+1) n := by
  have t : 1 ≤ scale N d n := by unfold scale; exact Nat.succ_le_of_lt (by positivity)
  have e : scale N (d+1) n = scale N d n * (N*N+1)*(n+1) := by
    simp only [scale,pow_succ]
    ring
  rw [e]
  have z : scale N d n + n*(N*(N*scale N d n)) ≤ scale N d n * (N*N+1)*(n+1) := by
    rw [show scale N d n * (N*N+1)*(n+1) = scale N d n + n*(N*(N*scale N d n)) +
      (scale N d n * n + scale N d n * N*N) by ring]
    exact Nat.le_add_right _ _
  exact (Nat.add_le_add_right t _).trans z

theorem Quiet.bound (h : Quiet A) (d : ℕ) (u : Word) (a : Reach A.table A.start i)
    (e : A.final j) (size : (future A.table i).card ≤ d) :
    val A.table u i j ≤ scale (Fintype.card Q) d u.length := by
  induction d generalizing i u with
  | zero =>
    have t := Finset.card_pos.mpr (show (future A.table i).Nonempty from
      ⟨i,mem_future.mpr (Reach.refl i)⟩)
    omega
  | succ d ih =>
    by_cases p : 0 < val A.table u i j
    · have r : i ∈ Useful A := ⟨a,j,e,u,(support _ _ _ _).mp p⟩
      rw [← stay_nil]
      refine le_trans (stay_bound _ _ (h i r) ?_) (scale_step _ _ _)
      intro v l y m ny
      have t := future_lt m ny
      exact (ih v (a.trans m) (by omega)).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.succ_le_succ l) _))
    · omega

theorem Quiet.poly (h : Quiet A) : Poly A := by
  let N := Fintype.card Q
  refine ⟨N*(N*N+1)^N,N,fun w => ?_⟩
  have a : acceptCount A w ≤ ∑ _ : Q, scale N N w.length := by
    apply Finset.sum_le_sum
    intro j _
    split
    · exact h.bound N w (Reach.refl _) ‹_› (Finset.card_le_univ _)
    · exact Nat.zero_le _
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,scale,N,mul_assoc] using a

theorem quiet_iff : Quiet A ↔ Poly A :=
  ⟨Quiet.poly,fun h _ p w _ r => h.returning p r w⟩

/-- The exponentially many accepting runs need not occur on the test words. -/
def Exponential (A : ReversalCore.NFA Q) :=
  ∃ u v w : Word, 0 < w.length ∧ ∀ n : ℕ, 2^n ≤ acceptCount A (u ++ copies w n ++ v)

theorem growth_dichotomy (p : ¬ Poly A) : Exponential A := by
  have z : ¬ Quiet A := fun h => p h.poly
  unfold Quiet at z
  push_neg at z
  obtain ⟨i,⟨⟨u,a⟩,j,f,⟨v,e⟩⟩,w,x,⟨r,t⟩,b⟩ := z
  have g : 2 ≤ val A.table (w++r) i i := by
    have d := Nat.mul_le_mul (show 2 ≤ val A.table w i x from b)
      (show 1 ≤ val A.table r x i from (support _ _ _ _).mpr t)
    rw [Nat.mul_one] at d
    exact d.trans (val_join _ _ _ _ x _)
  have l : 0 < (w++r).length := by
    by_contra! h
    have ze : w++r = [] := List.length_eq_zero_iff.mp (by omega)
    simp [ze,Matrix.one_apply] at g
  exact ⟨u,v,w++r,l,exponential a e f g⟩

theorem val_relabel {Z : Type} [Fintype Z] (A : ReversalCore.NFA Q) (e : Q ≃ Z)
    (w : Word) (x y : Q) :
    val (relabel A e).table w (e x) (e y) = val A.table w x y := by
  induction w generalizing x with
  | nil => simp [Matrix.one_apply]
  | cons b w ih =>
    rw [val_cons,val_cons,Matrix.mul_apply,Matrix.mul_apply]
    symm
    apply Fintype.sum_equiv e
    intro i
    rw [ih]
    simp [relabel]

theorem acceptCount_relabel {Z : Type} [Fintype Z] (A : ReversalCore.NFA Q) (e : Q ≃ Z)
    (w : Word) : acceptCount (relabel A e) w = acceptCount A w := by
  symm
  apply Fintype.sum_equiv e
  intro i
  have t := val_relabel A e w A.start i
  simp [relabel] at t ⊢
  rw [t]

theorem Poly.p_le (h : Poly A) (sep : A.separates u v) : WSA.p u v ≤ Fintype.card Q := by
  let e := Fintype.equivFin Q
  refine WSA.p_le ⟨_,le_rfl,relabel A e,?_,(relabel_accept A e u).mpr sep.1,
    fun v => sep.2 ((relabel_accept A e _).mp v)⟩
  obtain ⟨C,d,g⟩ := h
  exact ⟨C,d,fun w => by rw [acceptCount_relabel]; exact g _⟩

theorem below_cost (sep : A.separates u v) (small : Fintype.card Q < WSA.p u v) :
    Exponential A :=
  growth_dichotomy (fun h => (not_le_of_gt small) (h.p_le sep))

end
end WSA
