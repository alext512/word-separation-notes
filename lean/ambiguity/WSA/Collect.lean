import WSA.Window

/-! Local image calculations and a selector with exactly one surviving working input. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {q k n j s : ℕ} {S R : Set ℕ} {w : Word} {N : Tab ℕ}

theorem cell_out (j : ℕ) (S : Set ℕ) (y : ℕ) :
    y ∈ image (cell j) S ↔
      (y=j ∧ j+2 ∈ S) ∨ (y=j+1 ∧ j+3 ∈ S) ∨ (y≠j ∧ y≠j+3 ∧ y ∈ S) := by
  constructor
  · rintro ⟨x,h,(⟨rfl,e⟩|⟨rfl,e⟩|⟨a,b,rfl⟩)⟩
    · exact Or.inl ⟨e,h⟩
    · exact Or.inr (Or.inl ⟨e,h⟩)
    · exact Or.inr (Or.inr ⟨a,b,h⟩)
  · rintro (⟨e,h⟩|⟨e,h⟩|⟨a,b,h⟩)
    · exact ⟨_,h,Or.inl ⟨rfl,e⟩⟩
    · exact ⟨_,h,Or.inr (Or.inl ⟨rfl,e⟩)⟩
    · exact ⟨_,h,Or.inr (Or.inr ⟨a,b,rfl⟩)⟩

theorem cell_in (j : ℕ) (S : Set ℕ) (x : ℕ) :
    x ∈ image (opp (cell j)) S ↔
      (x=j+2 ∧ j ∈ S) ∨ (x=j+3 ∧ j+1 ∈ S) ∨ (x≠j ∧ x≠j+3 ∧ x ∈ S) := by
  constructor
  · rintro ⟨y,h,(⟨e,rfl⟩|⟨e,rfl⟩|⟨a,b,rfl⟩)⟩
    · exact Or.inl ⟨e,h⟩
    · exact Or.inr (Or.inl ⟨e,h⟩)
    · exact Or.inr (Or.inr ⟨a,b,h⟩)
  · rintro (⟨e,h⟩|⟨e,h⟩|⟨a,b,h⟩)
    · exact ⟨_,h,Or.inl ⟨e,rfl⟩⟩
    · exact ⟨_,h,Or.inr (Or.inl ⟨e,rfl⟩)⟩
    · exact ⟨_,h,Or.inr (Or.inr ⟨a,b,rfl⟩)⟩

theorem Move.cell (hq : 6 ≤ q) (h : k ≤ q) (hj : j+3 < k)
    (out : image (WSA.cell j) S = R) : Move (binaryTable q) k S R := by
  obtain ⟨w,p⟩ := local_word hq (lt_of_lt_of_le hj h)
  exact ⟨w,local_pins p hj,by rw [after,p,out]⟩

theorem Move.dual (hq : 6 ≤ q) (h : k ≤ q) (hj : j+3 < k)
    (out : image (opp (WSA.cell j)) S = R) : Move (revTab (binaryTable q)) k S R := by
  obtain ⟨w,p⟩ := local_word hq (lt_of_lt_of_le hj h)
  exact ⟨w.reverse,(local_pins p hj).rev,by rw [after,rev_path,p,out]⟩

theorem Move.refl (N : Tab ℕ) (k : ℕ) (S : Set ℕ) : Move N k S S :=
  (Route.refl N k S).move

theorem Move.change (hk : 12 ≤ k) (h : k ≤ q) {i j : ℕ} (hi : i < k) (hj : j < k) :
    Move (binaryTable q) k {i} {j} := by
  obtain ⟨w,p,r⟩ := carry_one hk h hi hj
  exact ⟨w,p,r.fwd⟩

theorem forward_collector (hk : 12 ≤ k) (h : k ≤ q) :
    Move (binaryTable q) k (work k) {0} := by
  have shrink (r : ℕ) (lo : 3 ≤ r) (hi : r ≤ k) :
      Move (binaryTable q) k (work r) (work 3) := by
    induction r,lo using Nat.le_induction with
    | base => exact .refl _ _ _
    | succ r lo ih =>
      refine Move.trans ?_ (ih (by omega))
      apply Move.cell (by omega) h (j := r-3) (by omega)
      ext y
      simp only [cell_out,work,Set.mem_setOf]
      omega
  refine (shrink k (by omega) le_rfl).trans (R := work 3) ?_
  refine Move.trans (R := work 2) ?_ ?_
  · apply Move.cell (by omega) h (j := 2) (by omega)
    ext y
    simp only [cell_out,work,Set.mem_setOf]
    omega
  · apply Move.cell (by omega) h (j := 1) (by omega)
    ext y
    simp only [cell_out,work,Set.mem_setOf,Set.mem_singleton_iff]
    omega

theorem dual_collector (hk : 12 ≤ k) (h : k ≤ q) :
    Move (revTab (binaryTable q)) k (work k) {k-1} := by
  let last (r : ℕ) : Set ℕ := {x | k-r ≤ x ∧ x < k}
  have shrink (r : ℕ) (lo : 3 ≤ r) (hi : r ≤ k) :
      Move (revTab (binaryTable q)) k (last r) (last 3) := by
    induction r,lo using Nat.le_induction with
    | base => exact .refl _ _ _
    | succ r lo ih =>
      refine Move.trans ?_ (ih (by omega))
      apply Move.dual (by omega) h (j := k-(r+1)) (by omega)
      ext y
      simp only [cell_in,last,Set.mem_setOf]
      omega
  rw [show work k = last k by ext y; simp [work,last]]
  refine (shrink k (by omega) le_rfl).trans (Move.trans (R := last 2) ?_ ?_)
  · apply Move.dual (by omega) h (j := k-6) (by omega)
    ext y
    simp only [cell_in,last,Set.mem_setOf]
    omega
  · apply Move.dual (by omega) h (j := k-5) (by omega)
    ext y
    simp only [cell_in,last,Set.mem_setOf,Set.mem_singleton_iff]
    omega

theorem Move.rev (m : Move (revTab N) k S R) : ∃ w, Pins N k w ∧ back N w S = R := by
  obtain ⟨w,p,e⟩ := m
  exact ⟨w.reverse,p.rev,by rw [back_rev,List.reverse_reverse,e]⟩

/-- Connect one available intermediate pair. The two collectors ensure that
all surviving working paths have the prescribed source and target. -/
theorem selector (hk : 12 ≤ k) (h : k ≤ q) {a b : ℕ} (ha : a < k) (hb : b < k) :
    ∃ w, Pins (binaryTable q) k w ∧
      ∀ i < k, ∀ j, Path (binaryTable q) w i j ↔ i = a ∧ j = b := by
  obtain ⟨g,pg,rg⟩ := carry_one hk h ha (j := k-1) (by omega)
  obtain ⟨u,pu,eu⟩ := (dual_collector hk h).rev
  obtain ⟨v,pv,ev⟩ := forward_collector hk h
  obtain ⟨d,pd,rd⟩ := carry_one hk h (i := 0) (by omega) hb
  obtain ⟨x,hx,ux⟩ : k-1 ∈ back (binaryTable q) u (work k) := by rw [eu]; exact rfl
  obtain ⟨y,hy,vy⟩ : 0 ∈ after (binaryTable q) v (work k) := by rw [ev]; exact rfl
  obtain ⟨c,pc,rc⟩ := carry_one hk h (i := x) (j := y) hx hy
  refine ⟨g ++ u ++ c ++ v ++ d,(((pg.cat pu).cat pc).cat pv).cat pd,?_⟩
  intro i hi j
  simp only [path_append]
  constructor
  · rintro ⟨z,⟨t,⟨l,⟨s,gs,ul⟩,ct⟩,vz⟩,dj⟩
    have hl := pu.inside (pg.inside hi gs) ul
    have es : s = k-1 := show s ∈ ({k-1} : Set ℕ) from
      eu ▸ (show s ∈ back (binaryTable q) u (work k) from ⟨l,hl,ul⟩)
    have ez : z = 0 := show z ∈ ({0} : Set ℕ) from
      ev ▸ (show z ∈ after (binaryTable q) v (work k) from ⟨t,pc.inside hl ct,vz⟩)
    exact ⟨rg.into _ (es ▸ gs),rd.out.unique (ez ▸ dj)⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,⟨_,⟨_,⟨_,rg.path,ux⟩,rc.path⟩,vy⟩,rd.path⟩

end
end WSA
