import Gap.Separate

/-! Quantitative form of the compression step for concrete counters.
The bound on the alphabet includes every possible change, at every state. -/
namespace WordSeparation.Gap.Probe
open GapCore GapCore.Probes
variable {A K O X : Type} [DecidableEq A] {P : Reports A} {e U : Nat}

omit [DecidableEq A] in
theorem flat_bound {f : K → List A} {b : Nat} {ps : List K}
    (h : ∀ p ∈ ps, (f p).length ≤ b) : (ps.flatMap f).length ≤ ps.length*b := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun q m => h q (List.mem_cons_of_mem _ m))) (h _ List.mem_cons_self)

structure Plan (A : Type) [DecidableEq A] where
  probes : List (Probe A)
  pattern : List A
  indices : List Nat
  pos : Nat → Nat
  nonempty : 0 < pattern.length
  fixed : (machine A).profile (listed probes) pattern = pattern
  edge : ∀ i ∈ indices, pos i+1 < pattern.length
  order : ∀ i ∈ indices, ∀ j ∈ indices, i < j → pos i < pos j

namespace Plan

def alphabet (S : Plan A) := S.probes.flatMap names

def small (S : Plan A) (e : Nat) :=
  S.indices.length ≤ 2*e ∧ S.pattern.length ≤ 800*e^2 ∧ S.alphabet.length ≤ 808*e^2

def accepts (S : Plan A) (lab : X → A) (test : Nat → X → X → Prop) (xs : List X) :=
  (machine A).Trimmed (listed S.probes) (xs.map lab) ∧
  (machine A).profile (listed S.probes) (xs.map lab) = S.pattern ∧
  Tests (listed S.indices) test S.pos ((machine A).trace (listed S.probes) lab xs)

theorem covers (S : Plan A) (q : Probe A → List Nat) (a : A)
    (h : (machine A).change (listed S.probes) q a) : a ∈ S.alphabet := by
  obtain ⟨p,hp,u⟩ := h
  exact List.mem_flatMap.mpr ⟨p,hp,named u⟩

end Plan

variable {xs : List O} {w : O → Int} {reports : O → List X}
    {lab : X → A} {test : Nat → X → X → Prop} {js : List Nat}

theorem compress (pos : 0 < e) (size : xs.length ≤ 2^(2*e))
    (scale : Scale P.m U) (len : P.m < 2^e)
    (cuts : P.boundaries ≤ e) (score : P.chi U ≤ e*U)
    (nonempty : 0 < P.m) (valid : ∀ i ∈ js, i+1 < P.m)
    (nz : GapCore.score xs w (fun o => (reports o).map lab = word P.desc 0 P.m ∧
      Tests (listed js) test id (reports o)) ≠ 0) :
    ∃ S : Plan A, S.small e ∧ (∀ i ∈ S.indices, i ∈ js) ∧
      GapCore.score xs w (fun o => S.accepts lab test (reports o)) ≠ 0 := by
  let V := word P.desc 0 P.m
  let M := machine A
  have vlen : V.length = P.m := by simp [V]
  have okV := distinguishes scale len cuts score
  obtain ⟨us,rs,ps,z,j,sub,d,lr,a,okp,matchZ,fixed,guard,order,final⟩ :=
    M.section_six (show 0 < V.length by omega) (js:=js)
      (fun i h => by rw [vlen]; exact valid i h) okV nz
  have du := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_trans d size)
  have dp := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_trans a size)
  have count : rs.length+ps.length ≤ 8*e := by omega
  have energy (p) (m : p ∈ rs++ps) : mass p (M.read M.init V p) ≤ 100*e := by
    unfold M mass
    rw [evaluated]
    exact (okp p m).2
  have pay := M.compressed_length matchZ fixed (progress_list _) energy
  have cap : z.length ≤ 800*e^2 := by
    apply Nat.le_trans pay
    apply Nat.le_trans (Nat.mul_le_mul_right _ count)
    rw [Nat.pow_two,show 800=8*100 by decide]
    exact Nat.le_of_eq (by ac_rfl)
  have ar : ((rs++ps).flatMap names).length ≤ 808*e^2 := by
    have low (p) (hp : p ∈ rs++ps) : (names p).length ≤ 101*e := by
      rw [names,List.length_map]
      have h := (okp p hp).1
      omega
    apply Nat.le_trans (flat_bound low)
    rw [List.length_append]
    apply Nat.le_trans (Nat.mul_le_mul_right _ count)
    rw [Nat.pow_two,show 808=8*101 by decide]
    exact Nat.le_of_eq (by ac_rfl)
  rw [combined] at fixed final
  obtain ⟨o,_,trim,eq,_⟩ := score_witness final
  have positive : 0 < z.length := by
    have h := M.rank_lt trim.1
    rw [eq,M.rank_zero] at h
    exact h
  let S : Plan A := ⟨rs++ps,z,us,j,positive,fixed,
    fun i hi => M.kept_lt (guard i hi).2.1,order⟩
  exact ⟨S,⟨du,cap,ar⟩,sub,final⟩

end WordSeparation.Gap.Probe
