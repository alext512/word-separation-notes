import WSA.Variation.Sign
import WSA.Walks

/-! A cycle among unmarked fixed sites would create two paths across one cut. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {Q : Type} [Fintype Q] {T : Tab Q} {f : Equiv.Perm Q} {H : Set Q}
  {i j s x y z : Q} {q p a b : ℕ} {u v w : Word}

theorem EU.cut (e : EU T) (h : Path T u x i) (g : Path T v i y)
    (k : Path T u x j) (l : Path T v j y) : i = j := by
  by_contra ne
  let a (z : Q) := val T u x z * val T v z y
  have t := Finset.sum_le_sum_of_subset_of_nonneg (f := a)
    (Finset.subset_univ ({i,j} : Finset Q)) (fun _ _ _ => Nat.zero_le _)
  have m : (∑ z, a z) ≤ 1 := by
    have r := e (u++v) x y
    rwa [val_append,Matrix.mul_apply] at r
  have z := t.trans m
  rw [Finset.sum_pair ne] at z
  have pi : 0 < a i := Nat.mul_pos ((support _ _ _ _).mpr h) ((support _ _ _ _).mpr g)
  have pj : 0 < a j := Nat.mul_pos ((support _ _ _ _).mpr k) ((support _ _ _ _).mpr l)
  omega

def outside (T : Tab Q) (H : Set Q) : Rel Q := fun i j => i ∉ H ∧ T true i j

omit [Fintype Q] in
theorem outside_first (r : rp (outside T H) a x y) (m : y ∉ H) : x ∉ H := by
  cases a with
  | zero => change x = y at r; rwa [r]
  | succ a => obtain ⟨_,p,_⟩ := r; exact p.1

omit [Fintype Q] in
theorem outside_read (sp : Spins T f) (stay : ∀ i, i ∉ H → f i = i)
    (r : rp (outside T H) (w.count true) x y) (m : y ∉ H) : Path T w x y := by
  induction w generalizing x with
  | nil => exact r
  | cons b w ih =>
    cases b
    · simp [List.count_cons] at r
      exact ⟨x,(sp x x).mpr (stay x (outside_first r m)),ih r⟩
    · simp [List.count_cons] at r
      obtain ⟨i,p,g⟩ := r
      exact ⟨i,p.2,ih g⟩

theorem no_outside_loop (e : EU T) (st : Strong T) (sp : Spins T f)
    (stay : ∀ i, i ∉ H → f i = i) (root : s ∈ H) (hp : 0 < p)
    (r : rp (outside T H) p x x) : False := by
  have m : x ∉ H := by
    cases p with
    | zero => omega
    | succ p => obtain ⟨_,a,_⟩ := r; exact a.1
  obtain ⟨u,i⟩ := st x s
  obtain ⟨v,j⟩ := st s x
  let z := copies (u++v) (p-1)
  have loop : Path T z x x := by
    unfold z
    rw [path_copies]
    exact rp_repeat (p := 1) (by rw [rp_one]; exact path_join i j) (one_dvd _)
  have a : p ∣ u.count true + (v++z).count true := by
    have t : u.count true + (v++z).count true = p*(u++v).count true := by
      simp only [z,List.count_append,count_copies]
      rw [← Nat.add_assoc,Nat.add_comm _ ((p-1)*_),← Nat.succ_mul,show (p-1).succ = p by omega]
    exact t ▸ dvd_mul_right _ _
  have full := rp_repeat r a
  rw [rp_add] at full
  obtain ⟨y,h,g⟩ := full
  have b := outside_first g m
  have eq := e.cut i (path_join j loop) (outside_read sp stay h b) (outside_read sp stay g m)
  exact b (eq ▸ root)

theorem no_outside (e : EU T) (st : Strong T) (sp : Spins T f)
    (stay : ∀ i, i ∉ H → f i = i) (root : s ∈ H) (size : Fintype.card Q ≤ q)
    (r : rp (outside T H) q x y) : False := by
  obtain ⟨z,_,p,_,_,hp,_,_,loop,_⟩ := spaced_loop size r (d := 1) (by simp)
  exact no_outside_loop e st sp stay root hp loop

def transient (T : Tab Q) (H : Set Q) : Tab Q := fun _ => outside T H
def runB (a : ℕ) : Word := List.replicate a true

theorem transient_val_le (T : Tab Q) (H : Set Q) (n : ℕ) (x y : Q) :
    val (transient T H) (runB n) x y ≤ val T (runB n) x y := by
  induction n generalizing x with
  | zero => simp [runB]
  | succ n ih =>
    rw [show runB (n+1) = true::runB n from List.replicate_succ,val_cons,val_cons,
      Matrix.mul_apply,Matrix.mul_apply]
    apply Finset.sum_le_sum
    intro z _
    apply Nat.mul_le_mul _ (ih _)
    simp only [indic_apply,transient,outside]
    split_ifs <;> first | omega | simp_all

theorem transient_zero (e : EU T) (st : Strong T) (sp : Spins T f)
    (stay : ∀ i, i ∉ H → f i = i) (root : s ∈ H) (size : Fintype.card Q ≤ q) :
    val (transient T H) (runB q) = 0 := by
  ext x y
  apply Nat.eq_zero_of_not_pos
  intro t
  have a := (support _ _ _ _).mp t
  have eq : ∀ n, Path (transient T H) (runB n) = rp (outside T H) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show runB (n+1) = true::runB n from List.replicate_succ,path_cons,ih]
      rfl
  rw [eq] at a
  exact no_outside e st sp stay root size a

end
end WSA
