import Gap.Suffix

/-! Count transport on the same permutation for all suffixes.
An untracked report and a silent tick use the very same signal. -/
namespace WordSeparation.Gap.Scheme
open scoped Classical
noncomputable section

variable (M : Scheme) {u : Option ℕ} {x y : List ℕ} {t : ℕ} {c : Cell}

def event (t : ℕ) (x y : List ℕ) (u : Option ℕ) :=
  (∀ i ∈ x, i < t) ∧ ((y = x ∧ u = none) ∨ (y = x++[t] ∧ u = M.filtered (lab M.p t)))

def flow (t : ℕ) (x : List ℕ) (u : Option ℕ) (c : Cell) :=
  if M.legal u c (M.perm u c) then M.track (t-1) x c else 0

theorem reached (b : ∀ i ∈ x, i < t) (c : Cell) :
    let a := M.filtered (lab M.p t)
    M.hit t (x++[t]) (M.perm a c) = M.flow t x a c := by
  dsimp only
  rw [hit,ends_step,num_map,flow]
  unfold track
  exact num_cond _ (fun w m => M.grow c (past b m))

theorem flow_internal (h : M.event t x y u) (a : M.perm u c ≠ source)
    (b : M.perm u c ≠ M.sink) :
    M.track t y (M.perm u c) = M.flow t x u c := by
  rcases h with ⟨l,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · unfold flow track
    exact num_cond _ (fun _ m => M.quiet (past l m) a)
  rw [M.track_inner _ _ a b]
  exact M.reached l c

theorem no_finish : ¬ M.legal none c M.sink := by
  rintro ⟨_,h|h⟩
  · simp [advance,wants] at h
  exact Nat.ne_of_lt h.2.1 (congrArg Prod.fst h.2.2.2.symm)

theorem flow_end (h : M.event t x y u) (b : M.perm u c = M.sink) :
    tally y M.accept = tally x M.accept + M.flow t x u c := by
  rcases h with ⟨l,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · rw [flow,b,if_neg M.no_finish,Nat.add_zero]
  rw [M.hit_sink,← b,M.reached l]

end
end WordSeparation.Gap.Scheme
