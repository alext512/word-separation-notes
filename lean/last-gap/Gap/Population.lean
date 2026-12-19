import Gap.Token

/-! The sum of the independent token scores is the number of matching
intervals. Each event has exactly one token arriving at the sink. -/
namespace WordSeparation.Gap.Scheme
open GapCore
open scoped Classical
noncomputable section

variable (M : Scheme) {u : Option ℕ} {x y : List ℕ} {t : ℕ} {F : Cell → Token}

structure Exact (t : ℕ) (x : List ℕ) (F : Cell → Token) : Prop where
  placement : ∃ f : Equiv.Perm Cell, (∀ i, (F i).cell = f i) ∧ (∀ i, f i ∈ M.cells ↔ i ∈ M.cells)
  flags : ∀ i, M.exactFlag t x (F i)
  sum : total M.cells (fun i => (F i).score) = tally x M.accept

theorem initial : M.Exact 0 [] seed where
  placement := ⟨Equiv.refl _,fun _ => rfl,fun _ => Iff.rfl⟩
  flags := M.flag_seed
  sum := by
    change total M.cells (fun _ => 0) = 0
    rw [total_const,Nat.mul_zero]

theorem in_cells (a : M.Exact t x F) {i : Cell} (m : i ∈ M.cells) : (F i).cell ∈ M.cells := by
  obtain ⟨f,e,d⟩ := a.placement
  rw [e,d]
  exact m

theorem exact_step (h : M.event t x y u) (a : M.Exact (t-1) x F) :
    M.Exact t y (fun i => M.play u (F i)) := by
  obtain ⟨f,e,d⟩ := a.placement
  let g := f.trans (M.perm u)
  have eg (i : Cell) : (M.play u (F i)).cell = g i := congrArg (M.perm u) (e i)
  have dg (i : Cell) : g i ∈ M.cells ↔ i ∈ M.cells := (M.perm_mem _ _).trans (d i)
  refine ⟨⟨g,eg,dg⟩,fun i => M.flag_play h (a.flags i),?_⟩
  let i := g.symm M.sink
  have eq : g i = M.sink := g.apply_symm_apply _
  have mem : i ∈ M.cells := (dg i).mp (eq.symm ▸ M.sink_in)
  have uniq (j : Cell) (ne : j ≠ i) : M.gain u (F j) = 0 := by
    apply if_neg
    rintro ⟨p,_⟩
    exact ne (g.injective ((eg j).symm.trans (p.trans eq.symm)))
  change total M.cells (fun j => (F j).score + M.gain u (F j)) = _
  rw [total_add,a.sum,isolated M.nd mem uniq]
  exact (M.gain_play h (a.flags i) ((eg i).trans eq)).symm

end
end WordSeparation.Gap.Scheme
