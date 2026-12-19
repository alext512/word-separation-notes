import Gap.Guard
import Gap.Records

/-! At most one timer is prescribed after any particular advance. -/
namespace WordSeparation.Gap
open GapCore.Overlap
open scoped Classical
noncomputable section

structure Scheme where
  S : Probe.Plan ℕ
  p : ℕ
  g : Values
  q : Values
  positive_size : 2 ≤ p
  modulus : ∀ i ∈ S.indices, 2 ≤ q i

def Scheme.good (M : Scheme) (k e : ℕ) :=
  M.S.small e ∧ M.p ≤ 44*k*e^2 ∧ ∀ i ∈ M.S.indices, M.q i ≤ 16*e+2

def Scheme.accept (M : Scheme) := M.S.accepts (lab M.p) (check M.g M.q)


namespace Scheme

abbrev size (M : Scheme) := M.S.pattern.length
def Here (M : Scheme) (j i : ℕ) := i ∈ M.S.indices ∧ M.S.pos i + 1 = j

variable (M : Scheme) {i j r : ℕ}

theorem unique (h : M.Here j i) (f : M.Here j r) : i = r := by
  obtain ⟨m,e⟩ := h
  obtain ⟨n,d⟩ := f
  rcases Nat.lt_trichotomy i r with lo|eq|hi
  · have := M.S.order i m r n lo
    omega
  · exact eq
  have := M.S.order r n i m hi
  omega

theorem internal (h : M.Here j i) : 0 < j ∧ j < M.size := by
  obtain ⟨hi,rfl⟩ := h
  exact ⟨Nat.succ_pos _,M.S.edge _ hi⟩

def spec (j : ℕ) : ℕ × ℕ :=
  if h : ∃ i, M.Here j i then
    let i := Classical.choose h
    (M.q i,M.g i % M.q i)
  else (1,0)

abbrev mu (j : ℕ) := (M.spec j).1
abbrev target (j : ℕ) := (M.spec j).2

theorem timer (h : M.Here j i) : M.spec j = (M.q i,M.g i % M.q i) := by
  have p := Exists.intro i h
  rw [spec,dif_pos p]
  dsimp only
  rw [M.unique (Classical.choose_spec p) h]

theorem trivial (h : ¬∃ i, M.Here j i) : M.spec j = (1,0) := by rw [spec,dif_neg h]

theorem valid (j : ℕ) : M.target j < M.mu j := by
  by_cases h : ∃ i, M.Here j i
  · obtain ⟨i,e⟩ := h
    have := M.modulus i e.1
    unfold mu target
    rw [M.timer e]
    exact Nat.mod_lt _ (by omega)
  unfold mu target
  rw [M.trivial h]
  decide

theorem positive (j : ℕ) : 0 < M.mu j := Nat.zero_lt_of_lt (M.valid j)

@[simp] theorem zero_spec : M.spec 0 = (1,0) := by
  apply M.trivial
  rintro ⟨i,h⟩
  exact Nat.lt_irrefl _ (M.internal h).1

@[simp] theorem end_spec : M.spec M.size = (1,0) := by
  apply M.trivial
  rintro ⟨i,h⟩
  exact Nat.lt_irrefl _ (M.internal h).2

theorem test_iff (j x : ℕ) :
    x % M.mu j = M.target j ↔ ∀ i, M.Here j i → x % M.q i = M.g i % M.q i := by
  constructor
  · intro h i hi
    unfold mu target at h
    rw [M.timer hi] at h
    exact h
  intro h
  unfold mu target
  by_cases f : ∃ i, M.Here j i
  · obtain ⟨i,hi⟩ := f
    rw [M.timer hi]
    exact h i hi
  rw [M.trivial f]
  exact Nat.mod_one _

end Scheme
end
end WordSeparation.Gap
