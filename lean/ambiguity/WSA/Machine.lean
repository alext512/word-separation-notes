import WSA.Rotor
import Mathlib.Tactic.IntervalCases

/-! The two letters of the binary construction. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {N : Tab ℕ} {a b q k n x y j : ℕ} {w : Word}

def cell (j : ℕ) : Rel ℕ := fun x y =>
  (x=j+2 ∧ y=j) ∨ (x=j+3 ∧ y=j+1) ∨ (x ≠ j ∧ x ≠ j+3 ∧ x=y)

theorem cell_idem (j : ℕ) : cell j ⨾ cell j = cell j := by
  funext x y
  apply propext
  constructor
  · rintro ⟨z,h,t⟩
    unfold cell at *
    omega
  · intro h
    by_cases e : x = j+3
    · exact ⟨y,h,by unfold cell at *; omega⟩
    · exact ⟨x,by unfold cell at *; omega,h⟩

theorem cell_congr {f : ℕ → ℕ} (inj : Function.Injective f)
    (e : ∀ i ≤ 3, f (a+i) = b+i) (x y : ℕ) :
    cell b (f x) (f y) ↔ cell a x y := by
  have p := e 0 (by decide)
  rw [Nat.add_zero,Nat.add_zero] at p
  simp only [cell,← e 2 (by decide),← e 3 (by decide),← e 1 (by decide)]
  rw [show (f y = b) = (y = a) by rw [← p]; exact propext inj.eq_iff,
      show (f x ≠ b) = (x ≠ a) by rw [← p]; simp [inj.eq_iff]]
  simp only [ne_eq,inj.eq_iff]

def cycle3 (a b c : ℕ) : Equiv.Perm ℕ := swap a b * swap b c

theorem cycle3_apply (a b c x : ℕ) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    cycle3 a b c x = if x=a then b else if x=b then c else if x=c then a else x := by
  rw [cycle3,Equiv.Perm.mul_apply,swap_apply_def,swap_apply_def]
  split_ifs <;> omega

def pairFlip : Equiv.Perm ℕ := swap 0 6 * swap 1 7
def triple : Equiv.Perm ℕ := cycle3 8 9 10
def scatter : Equiv.Perm ℕ := triple * pairFlip

theorem pair_formula (x : ℕ) :
    pairFlip x = if x=0 then 6 else if x=1 then 7 else if x=6 then 0 else
      if x=7 then 1 else x := by
  by_cases a : x = 1
  · subst x; decide
  by_cases b : x = 7
  · subst x; decide
  simp only [pairFlip,Perm.mul_apply,swap_apply_of_ne_of_ne a b,if_neg a,if_neg b]
  exact swap_apply_def _ _ _

theorem triple_formula (x : ℕ) :
    triple x = if x=8 then 9 else if x=9 then 10 else if x=10 then 8 else x :=
  cycle3_apply _ _ _ _ (by decide) (by decide) (by decide)

theorem scatter_large {i : ℕ} (h : 11 ≤ i) : scatter i = i := by
  have h1 : pairFlip i = i := by rw [pair_formula]; split_ifs <;> omega
  rw [scatter,Perm.mul_apply,h1,triple_formula]
  split_ifs <;> omega

theorem scatter_pow {i : ℕ} (h : 11 ≤ i) (n : ℕ) : (scatter^n) i = i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',Perm.mul_apply,ih,scatter_large h]

theorem scatter_three : scatter^3 = pairFlip := by
  ext i
  by_cases h : 11 ≤ i
  · rw [scatter_pow h,pair_formula]; split_ifs <;> omega
  · interval_cases i <;> decide

theorem scatter_four : scatter^4 = triple := by
  ext i
  by_cases h : 11 ≤ i
  · rw [scatter_pow h,triple_formula]; split_ifs <;> omega
  · interval_cases i <;> decide

theorem scatter_six : scatter^6 = 1 := by
  ext i
  by_cases h : 11 ≤ i
  · rw [scatter_pow h]; rfl
  · interval_cases i <;> decide

def binaryTable (q : ℕ) : Tab ℕ
  | false => graph (spin q 1)
  | true => cell 2 ⨾ graph scatter

theorem table_rotor (hq : 0 < q) : HasRotor (binaryTable q) q := ⟨hq,rfl⟩

theorem cell_away {i : ℕ} (away : i < j ∨ j+3 < i) (y : ℕ) :
    cell j i y ↔ i = y := by unfold cell; omega

theorem cell_away' {i : ℕ} (away : i < j ∨ j+3 < i) (y : ℕ) :
    cell j y i ↔ y = i := by unfold cell; omega

theorem cell_rigid (h : Path N w = cell j) (away : x < j ∨ j+3 < x) : Rigid N w x x := by
  constructor
  · rw [single_iff,h]
    exact fun y => (cell_away away y).trans eq_comm
  · rw [h]
    exact fun i => (cell_away' away i).mp

theorem perm_after_cell {f : Equiv.Perm ℕ} (h : Path N w = cell j ⨾ graph f)
    (away : x < j ∨ j+3 < x) : Rigid N w x (f x) := by
  constructor
  · rw [single_iff,h]
    intro i
    constructor
    · rintro ⟨t,a,b⟩
      change f t = i at b
      rw [← b,← (cell_away away t).mp a]
    · rintro rfl
      exact ⟨x,(cell_away away _).mpr rfl,rfl⟩
  · rw [h]
    rintro i ⟨t,a,b⟩
    have e : t = x := f.injective b
    subst t
    exact (cell_away' away _).mp a

theorem one_pin (hk : 11 ≤ k) (q : ℕ) : Pins (binaryTable q) k [true] := by
  intro i hi
  have p := perm_after_cell (N := binaryTable q) (w := [true]) (f := scatter) (j := 2)
    (by rw [path_bit]; rfl) (x := i) (by omega)
  rwa [scatter_large (hk.trans hi)] at p

theorem closed_table (hq : 11 ≤ q) : ClosedAt (binaryTable q) q := by
  intro b
  cases b
  · exact (table_rotor (by omega : 0 < q)).pins
  · exact one_pin hq q

theorem balance_table (hk : 11 ≤ k) (hq : 0 < q) : BalanceAt (binaryTable q) q k 11 :=
  ⟨hq,fun _ e => (table_rotor hq).multiple e,(one_pin (k := 11) le_rfl q 11 le_rfl).out,
    one_pin hk q⟩

theorem graph_comp (f g : Equiv.Perm ℕ) :
    graph f ⨾ graph g = graph (g*f : Equiv.Perm ℕ) := by
  funext i j
  simp only [graph,comp,exists_eq_left',Perm.mul_apply]

theorem scatter_commutes : graph scatter ⨾ cell 2 = cell 2 ⨾ graph scatter := by
  have e (i : ℕ) (l : i ≤ 3) : scatter (2+i) = 2+i := by interval_cases i <;> decide
  funext i j
  obtain ⟨z,rfl⟩ := scatter.surjective j
  simp only [comp,graph,exists_eq_left',scatter.injective.eq_iff,exists_eq_right]
  exact propext (cell_congr scatter.injective e _ _)

theorem ones_path (q n : ℕ) :
    Path (binaryTable q) (ones (n+1)) = cell 2 ⨾ graph (scatter^(n+1) : Equiv.Perm ℕ) := by
  induction n with
  | zero => simp [ones,binaryTable]
  | succ n ih =>
    rw [show ones (n+1+1) = [true] ++ ones (n+1) by
      simp only [ones,List.replicate_succ,List.singleton_append],
      path_append,path_bit,binaryTable,ih,comp_assoc,← comp_assoc (graph scatter),
      scatter_commutes,comp_assoc,graph_comp,← comp_assoc,cell_idem,pow_succ scatter (n+1)]

theorem ones_three (q : ℕ) :
    Path (binaryTable q) (ones 3) = cell 2 ⨾ graph pairFlip := by
  rw [ones_path q 2,show 2+1=3 by decide,scatter_three]

theorem ones_four (q : ℕ) :
    Path (binaryTable q) (ones 4) = cell 2 ⨾ graph triple := by
  rw [ones_path q 3,show 3+1=4 by decide,scatter_four]

theorem ones_six (q : ℕ) : Path (binaryTable q) (ones 6) = cell 2 := by
  rw [ones_path q 5,show 5+1=6 by decide,scatter_six]
  exact comp_id _

theorem align (ha : a+3 < q) (hb : b+3 < q) :
    ∃ n ≤ q, ∀ i ≤ 3, spin q n (a+i) = b+i := by
  by_cases h : a ≤ b
  · refine ⟨b-a,by omega,fun i hi => ?_⟩
    unfold spin
    split_ifs <;> omega
  · refine ⟨q-(a-b),by omega,fun i hi => ?_⟩
    unfold spin
    split_ifs <;> omega

theorem local_word (hq : 6 ≤ q) (hj : j+3 < q) :
    ∃ w, Path (binaryTable q) w = cell j := by
  obtain ⟨n,l,e⟩ := align hj (b := 2) (by omega)
  refine ⟨zeros n ++ ones 6 ++ zeros (q-n),?_⟩
  funext x y
  apply propext
  rw [conjugated_path (table_rotor (by omega : 0 < q)) l,ones_six]
  exact cell_congr (rotor l).injective e x y

theorem local_pins (h : Path N w = cell j) (hk : j+3 < k) : Pins N k w :=
  fun i hi => cell_rigid h (by omega)

end
end WSA
