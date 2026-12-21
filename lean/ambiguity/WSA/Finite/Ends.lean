import WSA.Finite.Columns

/-! With one copy of the comparison on either side, one endpoint has no other predecessors or successors. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace FiveCuts

variable {Q : Type} {T : Tab Q} {x y : Q} {u v w e g : Word} {H L : List Word}

variable {i j : Q} {B G : Word}

theorem menu_in (l : g ∈ H) (G : Word) (n : ℕ) :
    ∃ a b, choice n (three H) G = a ++ g ++ b := by
  obtain ⟨a,b,c⟩ := line_contains (twice H) l
  exact ⟨a ++ twice H,twice H ++ b ++ copies (G ++ three H) n.factorial,by
    simp only [choice,three,c,List.append_assoc]⟩

theorem to_stays (l : ∀ i, Reach T i x → i = x) (p : Path T (choice 3 (three H) G) i x) :
    Stays T x H := by
  intro g h
  obtain ⟨u,v,e⟩ := menu_in h G 3
  rw [e,path_append,path_append] at p
  obtain ⟨b,⟨a,_,s⟩,t⟩ := p
  rwa [l a ⟨_,path_join s t⟩,l b ⟨_,t⟩] at s

theorem from_stays (l : ∀ i, Reach T x i → i = x) (p : Path T (choice 3 (three H) G) x j) :
    Stays T x H := by
  intro g h
  obtain ⟨u,v,e⟩ := menu_in h G 3
  rw [e,path_append,path_append] at p
  obtain ⟨b,⟨a,r,s⟩,_⟩ := p
  rwa [l b ⟨_,path_join r s⟩,l a ⟨_,r⟩] at s

variable [Fintype Q]

theorem terminal (size : Fintype.card Q ≤ 3) (no : ¬ Reach T y x) :
    (∀ i, Reach T i x → i = x) ∨ ∀ j, Reach T y j → j = y := by
  by_contra! h
  obtain ⟨⟨i,a,b⟩,⟨j,c,d⟩⟩ := h
  exact fourth size b (show i ≠ y by rintro rfl; exact no a)
    (show i ≠ j by rintro rfl; exact no (c.trans a))
    (show x ≠ y by rintro rfl; exact no (.refl _))
    (show x ≠ j by rintro rfl; exact no c) d.symm

theorem sandwich (size : Fintype.card Q ≤ 3) (b : Covered T B H) (l : G ∈ H)
    (loc : LocalLE T (choice 3 (three H) B) (choice 3 (three H) G)) :
    let X := choice 3 (three H) G
    let Y := choice 3 (three H) B
    Path T (X ++ Y ++ X) ≤ Path T (X ++ X ++ X) := by
  dsimp only
  simp only [path_append]
  rintro i j ⟨y,⟨x,p,t⟩,q⟩
  refine ⟨y,⟨x,p,?_⟩,q⟩
  by_cases r : Reach T y x
  · exact loc x y r t
  rcases terminal size r with a|a
  · exact replace_row size (to_stays a p) b l 3 t
  · exact replace_col size (from_stays a q) b l 3 t

omit [Fintype Q] in
theorem surround (h : Path T (u ++ w ++ u) ≤ Path T (u ++ u ++ u)) :
    Path T (directed 3 u w) ≤ Path T (directed 3 u u) := by
  have t (v : Word) : directed 3 u v = copies u 2 ++ (u ++ v ++ u) ++ copies u 17 := by
    change copies u (2+1) ++ v ++ copies u (17+1) = _
    rw [copies_end,copies_succ u 17]
    simp only [List.append_assoc]
  rw [t,t,path_append,path_append,path_append T _ (copies u 17),
    path_append T (copies u 2) (u ++ u ++ u)]
  exact comp_mono (comp_mono le_rfl h) le_rfl

end FiveCuts

end
end WSA
