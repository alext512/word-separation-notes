import Gap.Sides
import Gap.Buckets

/-! Recover the exact signed moment of the two interval lists. -/
namespace WordSeparation.Gap
open GapCore GapCore.Overlap WordSeparation.Arithmetic.Moment
open scoped Classical
noncomputable section

variable {α : Type} {P : α → Prop} {xs : List α} {n N k s m e j : ℕ}
    {X Y : Stream N k} {g q : Values}

theorem one_term (nd : xs.Nodup)
    (u : ∀ a ∈ xs, P a → ∀ b ∈ xs, P b → a=b) (d : ℤ) :
    GapCore.score xs (fun _ => d) P = indicator (∃ i ∈ xs, P i) * d := by
  induction xs with
  | nil => simp [indicator]
  | cons a xs ih =>
    obtain ⟨nm,nd⟩ := List.nodup_cons.mp nd
    rw [score_cons,ih nd (fun a m p b n => u a (by simp [m]) p b (by simp [n]))]
    by_cases pa : P a
    · have h : ¬∃ i ∈ xs, P i := by
        rintro ⟨i,m,e⟩
        exact nm ((u a List.mem_cons_self pa i (by simp [m]) e).symm ▸ m)
      have yes : ∃ i ∈ a::xs, P i := ⟨a,List.mem_cons_self,pa⟩
      simp only [indicator,if_pos pa,if_pos yes,if_neg h,zero_mul,one_mul,add_zero]
    have eq : (∃ i ∈ a::xs, P i) ↔ ∃ i ∈ xs, P i := by simp [pa]
    rw [if_neg pa,zero_add,eq]

theorem record_nodup (X : Stream N k) (pk : 0 < k) : (record X).Nodup := by
  unfold record stamps
  apply List.Nodup.map_on _ List.nodup_range
  intro i hi j hj eq
  exact unique_time X pk (Nat.le_of_lt_succ (List.mem_range.mp hi)) (Nat.le_of_lt_succ (List.mem_range.mp hj)) (by simpa [stamp] using eq)

theorem at_time (X : Stream N k) (pk : 0 < k) (s m : ℕ) (g q : Values) (t : ℕ) (d : ℤ) :
    GapCore.score (slices (record X)) (fun _ => d) (fun v => Fits s m g q v ∧ time v = t) =
      indicator (Hit X s m (modulo g q) t) * d := by
  have eq : (∃ v ∈ slices (record X), Fits s m g q v ∧ time v = t) ↔
      Hit X s m (modulo g q) t := by
    constructor
    · rintro ⟨v,h,f,tm⟩
      obtain ⟨z,a,rfl⟩ := fit_hit pk h f
      exact ⟨z,a,by simpa using tm⟩
    · rintro ⟨z,a,tm⟩
      exact ⟨stamps X z m,(mem_record X).mpr ⟨z,m,a.1,rfl⟩,(fits_stamps pk a.1).mpr a,
        by simpa using tm⟩
  rw [← eq]
  apply one_term (slices_nodup _ (record_nodup X pk))
  rintro a ma ⟨fa,ta⟩ b mb ⟨fb,tb⟩
  obtain ⟨i,x,rfl⟩ := fit_hit pk ma fa
  obtain ⟨j,y,rfl⟩ := fit_hit pk mb fb
  have u := x.1
  have v := y.1
  have h := unique_time X pk (by omega : i ≤ N) (by omega : j ≤ N)
    (by simpa using ta.trans tb.symm)
  rw [h]

theorem score_by_time (P : List Nat → Prop) (xs : List (List Nat)) (w : ℕ → ℤ)
    (bound : ∀ v ∈ xs, P v → time v ≤ n) :
    GapCore.score xs (fun v => w (time v)) P = ∑ t ∈ Finset.range (n+1),
        GapCore.score xs (fun _ => w t) (fun v => P v ∧ time v = t) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [score_cons]
    simp_rw [score_cons]
    rw [Finset.sum_add_distrib,ih (fun v m => bound v (by simp [m]))]
    by_cases h : P a
    · have i : time a ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (bound a List.mem_cons_self h))
      simp [h,Finset.sum_ite_eq,i]
    simp [h]

theorem hit_moment (X : Stream N k) (pk : 0 < k) (b : X.time N ≤ n)
    (s m j : ℕ) (g q : Values) :
    GapCore.score (slices (record X)) (fun v => (time v : ℤ)^j) (Fits s m g q) =
      ∑ t ∈ Finset.range (n+1), indicator (Hit X s m (modulo g q) t) * (t:ℤ)^j := by
  rw [score_by_time _ _ (fun t => (t:ℤ)^j) (n:=n)]
  · exact Finset.sum_congr rfl fun t _ => at_time X pk s m g q t _
  intro v hv f
  obtain ⟨z,h,rfl⟩ := fit_hit pk hv f
  rw [time_stamps]
  have := h.1
  exact bounded X b (by omega)

theorem as_moment (pk : 0 < k) (bx : X.time N ≤ n) (by' : Y.time N ≤ n)
    (s m j : ℕ) (g q : Values) :
    GapCore.score (samples (record X) (record Y))
      (fun o => sign o * (time o.2 : ℤ)^j) (fun o => Fits s m g q o.2) =
      powerSum n (coefficient X Y s m (modulo g q)) j := by
  rw [score_both _ _ (fun v => (time v:ℤ)^j),
      hit_moment X pk bx,hit_moment Y pk by',← Finset.sum_sub_distrib]
  simp [powerSum,coefficient,sub_mul]

end
end WordSeparation.Gap
