import Gap.History

/-! A difference between the exact interval counts survives in the
residue of one token score. Its two other coordinates are finite. -/
namespace WordSeparation.Gap.Scheme
open GapCore
open ReversalCore (DAtMost)
open scoped Classical
noncomputable section

variable (M : Scheme) {w x y : Bits} {i : Cell} {q e : ℕ}

def observe (q : ℕ) (T : Token) := ((T.cell,T.live),T.score % q)

theorem transition {V W : Token} (h : observe q V = observe q W) (u : Option ℕ) :
    observe q (M.play u V) = observe q (M.play u W) := by
  obtain ⟨a,b,c⟩ := V
  obtain ⟨f,g,j⟩ := W
  obtain ⟨p,d⟩ := Prod.mk.inj h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (a,b)=(f,g) from p)
  refine Prod.ext rfl ?_
  exact Nat.ModEq.add_right (M.gain u ⟨a,b,c⟩) (show c ≡ j [MOD q] from d)

def one (w : Bits) (i : Cell) (q : ℕ) (x : Bits) := observe q (M.history w x i)

theorem budget_one (w : Bits) (m : i ∈ M.cells) (p : 0 < q) :
    Budget (M.cells.length*2*q) (M.one w i q) := by
  have bc : Budget M.cells.length (fun x => (M.history w x i).cell) :=
    Budget.values (fun x => M.in_cells (M.accurate w x) m)
  have bf : Budget 2 (fun x => (M.history w x i).live) := by
    refine ⟨[false,true],by decide,?_⟩
    intro x
    simp
  exact (bc.mul bf).mul (bounded_nat (f:=fun x => (M.history w x i).score % q)
    (fun _ => Nat.mod_lt _ p))

theorem total_modeq {xs : List Cell} {f g : Cell → ℕ}
    (h : ∀ i ∈ xs, f i ≡ g i [MOD q]) : total xs f ≡ total xs g [MOD q] := by
  induction xs with
  | nil => exact Nat.ModEq.refl _
  | cons i xs ih =>
    rw [total_cons,total_cons]
    exact (h i List.mem_cons_self).add (ih fun j m => h j (List.mem_cons_of_mem _ m))

theorem choose_one (neq : tally (times w x) M.accept % q ≠ tally (times w y) M.accept % q) :
    ∃ i ∈ M.cells, M.one w i q x ≠ M.one w i q y := by
  by_contra! h
  apply neq
  rw [← M.overlapping,← M.overlapping]
  exact total_modeq (fun i m => (Prod.mk.inj (h i m)).2)

theorem detect_one (l : 0 < w.length) (p : 0 < q)
    (neq : tally (times w x) M.accept % q ≠ tally (times w y) M.accept % q) :
    DAtMost ((M.p+w.length*M.S.alphabet.length)*(M.cells.length*2*q)) x y := by
  obtain ⟨i,m,d⟩ := M.choose_one neq
  refine Match.product l (lt_of_lt_of_le (by decide : 0 < 2) M.positive_size) _
    (M.budget_one _ m p) ?_ d
  intro a b same z sig
  change M.message w (a++[z]) = M.message w (b++[z]) at sig
  rw [one,one,M.history_add,M.history_add,sig]
  exact M.transition same _

theorem limit (w : Bits) (len : x.length+1 ≤ 2^e) :
    tally (times w x) M.accept ≤ 2^(2*e) := by
  rw [Nat.mul_comm 2 e,Nat.pow_mul]
  exact (select_le _ _).trans ((slices_length _).trans
    (Nat.pow_le_pow_left ((times_bound w x).trans len) 2))

end
end WordSeparation.Gap.Scheme
