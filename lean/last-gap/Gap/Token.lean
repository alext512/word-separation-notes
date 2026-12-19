import Gap.Flow

/-! One token stores a single cell, a live flag and a cumulative score.
The flag is cleared at the sink immediately after crediting a hit. -/
namespace WordSeparation.Gap.Scheme
open GapCore
open scoped Classical
noncomputable section

structure Token where
  cell : Cell
  live : Bool
  score : ℕ

def seed (i : Cell) : Token := ⟨i,decide (i = source),0⟩

variable (M : Scheme) {u : Option ℕ} {x y : List ℕ} {t : ℕ} {T : Token}

def passes (u : Option ℕ) (T : Token) :=
  T.live = true ∧ M.legal u T.cell (M.perm u T.cell)

def gain (u : Option ℕ) (T : Token) :=
  if M.perm u T.cell = M.sink ∧ M.passes u T then 1 else 0

def play (u : Option ℕ) (T : Token) : Token :=
  ⟨M.perm u T.cell, decide (M.perm u T.cell = source ∨
    (M.perm u T.cell ≠ M.sink ∧ M.passes u T)), T.score + M.gain u T⟩

def exactFlag (t : ℕ) (x : List ℕ) (T : Token) :=
  M.track t x T.cell = if T.live then 1 else 0

theorem flag_seed (i : Cell) : M.exactFlag 0 [] (seed i) := by
  simp [exactFlag,seed,M.track_nil]

theorem live_flow (h : M.exactFlag (t-1) x T) (u : Option ℕ) :
    M.flow t x u T.cell = if M.passes u T then 1 else 0 := by
  unfold exactFlag at h
  by_cases a : M.legal u T.cell (M.perm u T.cell) <;> simp [flow,h,passes,a]

theorem flag_play (e : M.event t x y u) (h : M.exactFlag (t-1) x T) :
    M.exactFlag t y (M.play u T) := by
  unfold exactFlag
  by_cases a : M.perm u T.cell = source
  · simp [play,a,M.track_source]
  by_cases b : M.perm u T.cell = M.sink
  · have ne : M.sink ≠ source := b ▸ a
    simp [play,b,ne,M.track_sink]
  simp [play,a,b,M.flow_internal e a b,M.live_flow h]

theorem gain_play (e : M.event t x y u) (h : M.exactFlag (t-1) x T)
    (b : (M.play u T).cell = M.sink) :
    tally y M.accept = tally x M.accept + M.gain u T := by
  change M.perm u T.cell = M.sink at b
  rw [M.flow_end e b,M.live_flow h,gain]
  simp [b]

theorem isolated {xs : List Cell} {i : Cell} {f : Cell → ℕ}
    (d : xs.Nodup) (m : i ∈ xs) (z : ∀ j, j ≠ i → f j = 0) : total xs f = f i := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp d
    rw [total_cons]
    by_cases h : a = i
    · subst a
      rw [total_congr (g:=fun _ => 0) (fun j hj => z j (by rintro rfl; contradiction)),total_const]
      simp
    rw [z a h,Nat.zero_add,ih d ((List.mem_cons.mp m).resolve_left (Ne.symm h))]

end
end WordSeparation.Gap.Scheme
