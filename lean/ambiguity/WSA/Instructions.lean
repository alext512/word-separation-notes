import WSA.Window

/-! Short spellings of the cycle, copy and merge on sites 11, k and k+1. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {q k a b x y s r : ℕ} {u v w : Word} {N : Tab ℕ} {f : Equiv.Perm ℕ}

theorem Mobile.doAt (m : Mobile q f) :
    ∃ w, ∀ i ≥ 6, Single (binaryTable q) w i (f i) := by
  obtain ⟨w,_,r⟩ := m.word
  exact ⟨w,fun i h => (r i h).out⟩

theorem cycle_instruction (hk : 12 ≤ k) :
    ∃ w, Single (binaryTable (k+2)) w 11 (k+1) ∧
      Single (binaryTable (k+2)) w k 11 ∧ Single (binaryTable (k+2)) w (k+1) k := by
  have m : Mobile (k+2) (cycle3 11 (k+1) k) := by
    apply two_swaps <;> first | omega | unfold DataSite; omega
  obtain ⟨w,h⟩ := m.doAt
  refine ⟨w,?_,?_,?_⟩
  · have g := h 11 (by omega)
    rw [cycle3_apply _ _ _ _ (by omega) (by omega) (by omega),if_pos rfl] at g
    exact g
  · have g := h k (by omega)
    rw [cycle3_apply _ _ _ _ (by omega) (by omega) (by omega),
      if_neg (by omega),if_neg (by omega),if_pos rfl] at g
    exact g
  · have g := h (k+1) (by omega)
    rw [cycle3_apply _ _ _ _ (by omega) (by omega) (by omega),
      if_neg (by omega),if_pos rfl] at g
    exact g

theorem fork_send (e : endsAt N u a = {x,y}) (p : Single N v x s) (t : Single N v y b) :
    endsAt N (u++v) a = {s,b} := by
  unfold Single at *
  rw [ends_append,e,show ({x,y} : Set ℕ) = {x} ∪ {y} by ext; simp [or_comm],after_union,
    after_singleton,after_singleton,p,t]
  ext
  simp [or_comm]

theorem copy_instruction (hk : 12 ≤ k) :
    ∃ w, endsAt (binaryTable (k+2)) w k = {k,11} ∧ Single (binaryTable (k+2)) w (k+1) (k+1) := by
  have m : Mobile (k+2) (swap k 8 * swap 6 11) := by
    apply two_swaps <;> first | omega | unfold DataSite; omega
  obtain ⟨u,h⟩ := m.doAt
  obtain ⟨v,p⟩ := local_word (q := k+2) (j := 6) (by omega) (by omega)
  have a := h k (by omega)
  have b := h (k+1) (by omega)
  have c := h 8 (by omega)
  have d := h 6 (by omega)
  rw [Perm.mul_apply,swap_apply_of_ne_of_ne (by omega : k ≠ 6) (by omega : k ≠ 11),swap_apply_left] at a
  rw [Perm.mul_apply,swap_apply_of_ne_of_ne (by omega : k+1 ≠ 6) (by omega : k+1 ≠ 11),
    swap_apply_of_ne_of_ne (by omega) (by omega)] at b
  rw [Perm.mul_apply,swap_apply_of_ne_of_ne (by omega : (8:ℕ) ≠ 6) (by omega : (8:ℕ) ≠ 11),swap_apply_right] at c
  rw [Perm.mul_apply,swap_apply_left,swap_apply_of_ne_of_ne (by omega) (by omega)] at d
  have e : endsAt (binaryTable (k+2)) (u++v) k = {8,6} := by
    rw [a.thenEnds,endsAt,p]
    ext i
    simp [cell,or_comm,eq_comm]
  exact ⟨_,fork_send e c d,(b.cat (cell_rigid p (by omega)).out).cat b⟩

theorem merge_instruction (hk : 12 ≤ k) :
    ∃ w, Single (binaryTable (k+2)) w k (k+1) ∧
      Single (binaryTable (k+2)) w (k+1) k ∧ Single (binaryTable (k+2)) w 11 k := by
  have m : Mobile (k+2) (swap 11 7 * swap (k+1) 9) := by
    apply two_swaps <;> first | omega | unfold DataSite; omega
  have n : Mobile (k+2) (cycle3 7 k (k+1)) := by
    apply two_swaps <;> first | omega | unfold DataSite; omega
  obtain ⟨u,h⟩ := m.doAt
  obtain ⟨w,g⟩ := n.doAt
  obtain ⟨v,p⟩ := local_word (q := k+2) (j := 6) (by omega) (by omega)
  have a := h k (by omega)
  have b := h (k+1) (by omega)
  have c := h 11 (by omega)
  rw [Perm.mul_apply,swap_apply_of_ne_of_ne (by omega : k ≠ k+1) (by omega : k ≠ 9),
    swap_apply_of_ne_of_ne (by omega) (by omega)] at a
  rw [Perm.mul_apply,swap_apply_left,swap_apply_of_ne_of_ne (by omega) (by omega)] at b
  rw [Perm.mul_apply,swap_apply_of_ne_of_ne (by omega : 11 ≠ k+1) (by omega : (11:ℕ) ≠ 9),swap_apply_left] at c
  have d := g 7 (by omega)
  have e := g k (by omega)
  rw [cycle3_apply _ _ _ _ (by omega) (by omega) (by omega),if_pos rfl] at d
  rw [cycle3_apply _ _ _ _ (by omega) (by omega) (by omega),if_neg (by omega),if_pos rfl] at e
  have j : Single (binaryTable (k+2)) v 7 7 := by
    rw [single_iff,p]
    intro i
    simp [cell,eq_comm]
  have z : Single (binaryTable (k+2)) v 9 7 := by
    rw [single_iff,p]
    intro i
    simp [cell]
  exact ⟨_,(a.cat (cell_rigid p (by omega)).out).cat e,(b.cat z).cat d,(c.cat j).cat d⟩

theorem three_short (c : ClosedAt N q) (w : Word) (x y z : ℕ) :
    ∃ u, u.length ≤ stepCost q ∧ endsAt N u x = endsAt N w x ∧
      endsAt N u y = endsAt N w y ∧ endsAt N u z = endsAt N w z := by
  obtain ⟨u,l,a,b,d,_⟩ := shorten_four c w {x} {y} {z} ∅ ∅ ∅ ∅ ∅
  simp only [after_singleton] at a b d
  exact ⟨u,l,a,b,d⟩

theorem binary_wiring (hk : 12 ≤ k) :
    Nonempty (Wiring (binaryTable (k+2)) 11 k (k+1) (stepCost (k+2))) := by
  have c := closed_table (q := k+2) (by omega)
  obtain ⟨R,x,y,z⟩ := cycle_instruction hk
  obtain ⟨I,m,n⟩ := copy_instruction hk
  obtain ⟨J,a,b,d⟩ := merge_instruction hk
  obtain ⟨U,l,r,s,t⟩ := three_short c R 11 k (k+1)
  obtain ⟨V,o,e,f,_⟩ := three_short c I k (k+1) 11
  obtain ⟨W,j,h,g,i⟩ := three_short c J k (k+1) 11
  exact ⟨⟨by omega,U,V,W,l,o,j,r.trans x,s.trans y,t.trans z,e.trans m,
    f.trans n,h.trans a,g.trans b,i.trans d⟩⟩

def Wiring.first {a b s : Fin q} (W : Wiring N s.val a.val b.val r) (c : ClosedAt N q) :
    Wiring (WSA.first N q) s a b r where
  different := fun e => W.different (congrArg Fin.val e)
  R := W.R
  I := W.I
  J := W.J
  lenR := W.lenR
  lenI := W.lenI
  lenJ := W.lenJ
  rs := Single.first c W.rs
  ra := Single.first c W.ra
  rb := Single.first c W.rb
  ia := by
    ext x
    have e := Set.ext_iff.mp W.ia x.val
    simp only [endsAt,Set.mem_setOf,Set.mem_insert_iff,Set.mem_singleton_iff,first_path c,
      Fin.ext_iff] at e ⊢
    exact e
  ib := Single.first c W.ib
  ja := Single.first c W.ja
  jb := Single.first c W.jb
  js := Single.first c W.js

end
end WSA
