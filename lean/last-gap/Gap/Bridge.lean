import Gap.Choose
import Gap.Hits
import Gap.Compress
import Gap.Collision

/-! Feed one passing copy and the signed class of observations to the
counter compression theorem. The tests still refer to the original times. -/
namespace WordSeparation.Gap
open GapCore GapCore.Probes GapCore.Overlap
open scoped Classical
noncomputable section

variable {N k n h m s z e p U : ℕ} {X Y T : Stream N k} {g q : Values}

theorem label_time {v w : List ℕ} (same : v.map (lab p) = w.map (lab p)) :
    lab p (time v) = lab p (time w) := by
  have f (x : List ℕ) : lab p (time x) = time (x.map (lab p)) := by
    cases x <;> simp [time,lab]
  rw [f,same,← f]

theorem reduce_fit {v w : List ℕ} (h : Fits s m g q v) :
    (Fits s m g q w ∧ w.map (lab p) = v.map (lab p)) ↔
      (w.map (lab p) = v.map (lab p) ∧ Tests (listed (List.range m)) (check g q) id w) := by
  refine ⟨fun a => ⟨a.2,a.1.2.2⟩,?_⟩
  rintro ⟨a,b⟩
  have same := congrArg List.length a
  rw [List.length_map,List.length_map,h.1] at same
  refine ⟨⟨same,?_,b⟩,a⟩
  rw [← h.2.1,← lab_zero p,← lab_zero p (time v),label_time a]

theorem stamp_inc (X : Stream N k) (pk : 0 < k) (fit : s+m ≤ N) :
    Increasing (m+1) (stamp X s) := by
  intro i hi
  exact strict X pk (by omega : s+i < s+(i+1)) (by omega)

theorem description (X : Stream N k) (p z m : ℕ) :
    (stamps X z m).map (lab p) = word (lab p ∘ stamp X z) 0 (m+1) := by
  simp only [stamps,word,slots,Nat.sub_zero,List.map_map,List.range_eq_range']

theorem witness_record {v : List Nat} (pk : 0 < k) (fit : s+m ≤ N)
    (mass : score (m+1) (stamp X s) U p ≤ e*U)
    (seen : v ∈ slices (record T)) (matched : Fits s m (window X s) q v)
    (err : Guarded T m e (window X s) q) :
    ∃ P : Reports ℕ, P.m = m+1 ∧ P.boundaries ≤ e ∧ P.chi U ≤ e*U ∧
      v.map (lab p) = word P.desc 0 P.m := by
  obtain ⟨i,f,rfl⟩ := fit_hit pk seen matched
  have prec := err i f.1 f.2.2
  have rs : Respects (m+1) p (stamp T i) (lab p ∘ stamp T i) :=
    fun _ _ _ _ eq => lab_mod eq
  have ref := stamp_inc X pk fit
  have obs := stamp_inc T pk f.1
  refine ⟨fromGaps ref obs rs,rfl,?_,mass,description _ _ _ _⟩
  rw [boundaries_eq_errors]
  exact prec

theorem reach_plan (pk : 0 < k) (pe : 0 < e) (fit : s+m ≤ N)
    (len : m+1 < 2^e) (size : (samples (record X) (record Y)).length ≤ 2^(2*e))
    (ok : Selected X Y s m h e q) (scale : Scale (m+1) U)
    (mass : score (m+1) (stamp X s) U p ≤ e*U) {j : ℕ}
    (nz : ¬ p ∣ (GapCore.score (samples (record X) (record Y))
      (fun o => sign o * (time o.2 : ℤ)^j) (fun o => Fits s m (window X s) q o.2)).natAbs) :
    ∃ S : Probe.Plan ℕ, S.small e ∧ (∀ i ∈ S.indices, 2 ≤ q i ∧ q i ≤ 16*e+2) ∧
      tally (record X) (S.accepts (lab p) (check (window X s) q)) ≠
      tally (record Y) (S.accepts (lab p) (check (window X s) q)) := by
  let tag := fun o : Item => o.2.map (lab p)
  obtain ⟨t,mt,ft,c⟩ := bucket (fun o : Item => time o.2) tag
    (fun _ _ _ _ _ _ same => lab_mod (label_time same)) nz
  have src : ∃ P : Reports ℕ, P.m = m+1 ∧ P.boundaries ≤ e ∧ P.chi U ≤ e*U ∧
      tag t = word P.desc 0 P.m := by
    rcases mem_sample mt with a|a
    · exact witness_record pk fit mass a ft ok.left
    exact witness_record pk fit mass a ft ok.right
  obtain ⟨P,hm,bd,lim,desc⟩ := src
  have nz' : GapCore.score (samples (record X) (record Y)) sign
      (fun o => o.2.map (lab p) = word P.desc 0 P.m ∧
        Tests (listed (List.range m)) (check (window X s) q) id o.2) ≠ 0 := by
    rw [← desc]
    exact (score_congr sign (fun _ _ => reduce_fit ft)).symm ▸ c
  obtain ⟨S,small,sub,ne⟩ := Probe.compress (reports:=Prod.snd) pe size
    (hm.symm ▸ scale : Scale P.m U) (by omega) bd lim (by omega)
    (fun i a => by have := List.mem_range.mp a; omega) nz'
  exact ⟨S,small,fun i a => ok.bound i (List.mem_range.mp (sub i a)),different_counts _ ne⟩

end
end WordSeparation.Gap
