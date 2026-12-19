import Gap.Pool

/-! Select one guarded counter modulus per slot with a deterministic
potential for all windows. -/
namespace WordSeparation.Gap
open GapCore GapCore.Overlap WordSeparation.Arithmetic.Clocks
open scoped Classical
noncomputable section

def agrees (m : ℕ) (g q w : Values) := ∀ j < m, w j % q j = g j % q j
def misses (m : ℕ) (g w : Values) := span (fun j => if g j = w j then 0 else 1) 0 m
def toll (m : ℕ) (g q w : Values) :=
  if agrees m g q w then 2^(misses m g w) else 0

def extend (q : Values) (m v : ℕ) : Values := fun i => if i = m then v else q i

variable {m e a b : ℕ} {g q w : Values}

theorem agrees_next (m v : ℕ) (g q w : Values) :
    agrees (m+1) g (extend q m v) w ↔ agrees m g q w ∧ w m % v = g m % v := by
  constructor
  · intro h
    exact ⟨fun i hi => by simpa [extend,ne_of_lt hi] using h i (by omega),
      by simpa [extend] using h m (by omega)⟩
  · rintro ⟨h,t⟩ i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|u
    · simpa [extend] using t
    simpa [extend,ne_of_lt u] using h i u

theorem toll_next (m v : ℕ) (g q w : Values) :
    toll (m+1) g (extend q m v) w =
      if g m = w m then toll m g q w else
        if w m % v = g m % v then toll m g q w * 2 else 0 := by
  unfold toll
  rw [agrees_next]
  have z : misses (m+1) g w = misses m g w + (if g m = w m then 0 else 1) :=
    span_succ _ (Nat.zero_le _)
  rw [z]
  by_cases h : g m = w m
  · simp [h]
  by_cases a : agrees m g q w
  · simp [a,h,pow_succ]
  simp [a,h]

theorem pay (hg : g m ≤ 2^e) (ha : a ≤ 2^e) (hb : b ≤ 2^e) (hw : w m ≤ 2^e) (q : Values) :
    total (candidates e (g m) a b) (fun v => toll (m+1) g (extend q m v) w) ≤
    (candidates e (g m) a b).length * toll m g q w := by
  simp_rw [toll_next]
  by_cases h : g m = w m
  · simp only [if_pos h,total_const,le_refl]
  simp only [if_neg h]
  apply le_trans (keep_mono _ _ _)
  apply le_trans (conflict hw hg (Ne.symm h) _ _)
  rw [← Nat.mul_assoc,Nat.mul_right_comm,show e*2*2=4*e by omega]
  exact Nat.mul_le_mul_right _ (left_over hg ha hb)

def Valid (m e a b : ℕ) (g q : Values) :=
  ∀ j < m, q j ∈ candidates e (g j) a b

theorem select (e m a b : ℕ) (g : Values) (xs : List Values) (p : 0 < e)
    (pa : a ≤ 2^e) (pb : b ≤ 2^e) (hg : ∀ i < m, g i ≤ 2^e)
    (hx : ∀ x ∈ xs, ∀ i < m, x i ≤ 2^e) :
    ∃ q, Valid m e a b g q ∧ total xs (toll m g q) ≤ xs.length := by
  induction m with
  | zero =>
    refine ⟨fun _ => 2,fun _ h => False.elim (Nat.not_lt_zero _ h),?_⟩
    have eq : toll 0 g (fun _ => 2) = fun _ => 1 := by
      funext w
      simp [toll,agrees,misses]
    simp [eq,total_const]
  | succ m ih =>
    obtain ⟨q,ok,lim⟩ := ih (fun i a => hg i (by omega)) (fun w h i u => hx w h i (by omega))
    let S := candidates e (g m) a b
    have u := hg m (Nat.lt_succ_self _)
    have plus : 0 < S.length :=
      lt_of_lt_of_le (by omega : 0 < 4*e) (left_over u pa pb)
    have bound : total S (fun v => total xs (toll (m+1) g (extend q m v))) ≤ S.length*xs.length := by
      rw [exchange]
      apply le_trans _ (Nat.mul_le_mul_left S.length lim)
      rw [← total_mul]
      exact total_le (fun w h => pay u pa pb (hx w h m (Nat.lt_succ_self _)) q)
    obtain ⟨v,hv,price⟩ := average plus bound
    refine ⟨extend q m v,?_,price⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|t
    · simpa [extend] using hv
    simpa [extend,ne_of_lt t] using ok i t

theorem slot_moduli (e m a b : ℕ) (g : Values) (xs : List Values) (p : 0 < e)
    (pa : a ≤ 2^e) (pb : b ≤ 2^e) (hg : ∀ i < m, g i ≤ 2^e)
    (hx : ∀ x ∈ xs, ∀ i < m, x i ≤ 2^e) (len : xs.length ≤ 2^e) :
    ∃ q, (∀ j < m, 2 ≤ q j ∧ q j ≤ 16*e+2) ∧ Distinguishes g q m a b ∧
      ∀ w ∈ xs, agrees m g q w → misses m g w ≤ e := by
  obtain ⟨q,ok,h⟩ := select e m a b g xs p pa pb hg hx
  refine ⟨q,?_,?_,?_⟩
  · intro j hj
    have := inside (keep_iff.mp (ok j hj)).1
    omega
  · intro j hj x h1 h2 eq
    obtain ⟨f,u⟩ := (keep_iff.mp (ok j hj)).2
    rcases h1 with rfl|rfl
    · exact f ⟨Ne.symm h2,eq.symm⟩
    exact u ⟨Ne.symm h2,eq.symm⟩
  · intro w hw same
    have z := (one_le_sum hw (toll m g q)).trans (h.trans len)
    rw [toll,if_pos same] at z
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp z

end
end WordSeparation.Gap
