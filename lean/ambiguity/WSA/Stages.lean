import WSA.Collect

/-! The same four-site operation supplies deletion, forward growth and backward tests. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {k q n j s : ℕ} {S R : Set ℕ} {A B : Finset ℕ} {N : Tab ℕ} {w : Word}

/-- A test specifies all the paths from working inputs. -/
def Test (N : Tab ℕ) (k s : ℕ) (S : Set ℕ) := ∃ w, Finish N k s S w

theorem Test.pre (t : Test N k s R) (p : Pins N k w)
    (e : back N w Rᶜ = Sᶜ) : Test N k s S := by
  obtain ⟨v,f⟩ := t
  refine ⟨w++v,p.cat f.pins,?_⟩
  intro i hi y
  have m : (∃ z, z ∉ R ∧ Path N w i z) ↔ i ∉ S := Set.ext_iff.mp e i
  rw [path_append]
  constructor
  · rintro ⟨z,a,b⟩
    obtain ⟨r,g⟩ := (f.row _ (p.inside hi a) _).mp b
    exact ⟨m.mp ⟨z,r,a⟩,g⟩
  · rintro ⟨r,rfl⟩
    obtain ⟨z,g,a⟩ := m.mpr r
    exact ⟨z,a,(f.row _ (p.inside hi a) _).mpr ⟨g,rfl⟩⟩

theorem Test.via (t : Test N k s R) (r : Route N k S R) : Test N k s S := by
  obtain ⟨w,p,g⟩ := r
  exact t.pre p g.inv

theorem Test.cell (t : Test (binaryTable q) k s R) (hq : 6 ≤ q) (h : k ≤ q) (hj : j+3 < k)
    (e : image (opp (WSA.cell j)) Rᶜ = Sᶜ) : Test (binaryTable q) k s S := by
  obtain ⟨w,p⟩ := local_word hq (lt_of_lt_of_le hj h)
  exact t.pre (local_pins p hj) (by rw [back_rev,after,rev_path,p,e])

theorem Route.cell (hq : 6 ≤ q) (h : k ≤ q) (hj : j+3 < k)
    (out : image (WSA.cell j) S = R)
    (inv : image (opp (WSA.cell j)) Rᶜ = Sᶜ) : Route (binaryTable q) k S R := by
  obtain ⟨w,p⟩ := local_word hq (lt_of_lt_of_le hj h)
  exact ⟨w,local_pins p hj,by rw [after,p,out],by rw [back_rev,after,rev_path,p,inv]⟩

def pack (A : Finset ℕ) (n : ℕ) := A ∪ Finset.Ico 10 (10+n)

theorem mem_pack (A : Finset ℕ) (n i : ℕ) :
    i ∈ pack A n ↔ i ∈ A ∨ 10 ≤ i ∧ i < 10+n := by simp [pack]

theorem pack_card (n : ℕ) (w : Within 10 A) : (pack A n).card = A.card + n := by
  have d : Disjoint A (Finset.Ico 10 (10+n)) :=
    Finset.disjoint_left.mpr fun i m g => (not_le_of_gt (w i m)) (Finset.mem_Ico.mp g).1
  rw [pack,Finset.card_union_of_disjoint d,Nat.card_Ico,Nat.add_sub_cancel_left]

theorem pack_block (l : 10+n ≤ k) (w : Within 10 A) (m : A.card ≤ 5)
    (eq : ∀ i < 6, i ∈ A ↔ i ∈ front) : Block k (pack A n) := by
  constructor
  · intro i hi
    rcases (mem_pack _ _ _).mp hi with hi|hi
    · have := w i hi
      omega
    · exact lt_of_lt_of_le hi.2 l
  · rw [pack_card n w]
    omega
  · refine ⟨0,by omega,fun i hi => ?_⟩
    have r : i < 6 := by unfold Away at hi; omega
    rw [mem_pack,eq i r,or_iff_left (by omega)]
    rfl

def square (n : ℕ) := pack {0,2,4,6} n
def base3 (n : ℕ) := pack {0,2,4} n
def sprout (n : ℕ) := pack {0,2,4,8} n
def plus8 (n : ℕ) := pack {0,2,4,6,8} n
def plus9 (n : ℕ) := pack {0,2,4,6,9} n

theorem shapes (l : 10+n ≤ k) :
    (Block k (square n) ∧ (square n).card = 4+n) ∧
    (Block k (base3 n) ∧ (base3 n).card = 3+n) ∧
    (Block k (sprout n) ∧ (sprout n).card = 4+n) ∧
    (Block k (plus8 n) ∧ (plus8 n).card = 5+n) ∧
    (Block k (plus9 n) ∧ (plus9 n).card = 5+n) := by
  have g (A : Finset ℕ) (t : ℕ) (a : Within 10 A) (e : A.card=t) (m : t ≤ 5)
      (z : ∀ i < 6, i ∈ A ↔ i ∈ front) : Block k (pack A n) ∧ (pack A n).card = t+n :=
    ⟨pack_block l a (e.trans_le m) z,by rw [pack_card n a,e]⟩
  refine ⟨g _ _ ?_ ?_ ?_ ?_,g _ _ ?_ ?_ ?_ ?_,g _ _ ?_ ?_ ?_ ?_,
    g _ _ ?_ ?_ ?_ ?_,g _ _ ?_ ?_ ?_ ?_⟩ <;>
    first | decide | (intro i hi; simp [front] at * <;> omega)

theorem drop_stage (hk : 12 ≤ k) (h : k ≤ q) (n : ℕ) :
    Route (binaryTable q) k ↑(square n) ↑(base3 n) := by
  apply Route.cell (by omega) h (j := 6) (by omega)
  · ext i
    simp [cell_out,square,base3,mem_pack]
    omega
  · ext i
    simp [cell_in,square,base3,mem_pack]
    omega

theorem grow_stage (hk : 12 ≤ k) (h : k ≤ q) (n : ℕ) :
    Move (binaryTable q) k ↑(sprout n) ↑(plus8 n) := by
  apply Move.cell (by omega) h (j := 6) (by omega)
  ext i
  simp [cell_out,sprout,plus8,mem_pack]
  omega

theorem pre_stage (hk : 12 ≤ k) (h : k ≤ q)
    (t : Test (binaryTable q) k s ↑(plus9 n)) :
    Test (binaryTable q) k s ↑(square n) := by
  apply t.cell (by omega) h (j := 6) (by omega)
  ext i
  simp [cell_in,square,plus9,mem_pack]
  omega

theorem seed_stage (hk : 12 ≤ k) (h : k ≤ q) :
    Move (binaryTable q) k {11} ↑(square 0) := by
  refine (Move.change hk h (i := 11) (j := 6) (by omega) (by omega)).trans
    (Move.trans (R := {4,6}) ?_ (Move.trans (R := {2,4,6}) ?_ ?_))
  · apply Move.cell (by omega) h (j := 4) (by omega)
    ext i
    simp [cell_out]
    omega
  · apply Move.cell (by omega) h (j := 2) (by omega)
    ext i
    simp [cell_out]
    omega
  · apply Move.cell (by omega) h (j := 0) (by omega)
    ext i
    simp [cell_out,square,mem_pack]
    omega

end
end WSA
