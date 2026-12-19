import Returns.Contract

/-! A common entry suffix over the compiled alphabet, using DFA.descent.
The final nonempty action can be any prescribed protected word. -/
namespace WordSeparation.Returns
open DFA Finset
open scoped Classical
noncomputable section

variable {E : Type} [Fintype E] {A : Finset Word} {k m L : ℕ}

abbrev Task (E : Type) := DFA.Table E × E

def endpoint (i : Task E) (w : List Word) := run i.1 i.2 w.flatten
def ready (A : Finset Word) (i : Task E) (w : List Word) := Inside i.1 A (endpoint i w)
def potential (A : Finset Word) (i : Task E) (w : List Word) :=
  (forward i.1 A (endpoint i w)).card

theorem down (i : Task E) (xs ys : List Word) (allowed : Over (pairs A) ys) :
    potential A i (xs++ys) ≤ potential A i xs := by
  simp only [potential,endpoint,List.flatten_append,run_append]
  exact card_le_card (forward_mono ((pairs_all allowed).path _ _))

theorem drop (full : ∀ t : DFA.Table E, Full t A) (i : Task E) (xs : List Word)
    (h : ¬ready A i xs) :
    ∃ a ∈ pairs A, potential A i (xs++[a]) < potential A i xs := by
  obtain ⟨a,ma,e⟩ := exiting (full i.1) h
  refine ⟨a,ma,?_⟩
  simpa only [potential,endpoint,List.flatten_append,List.flatten_cons,List.flatten_nil,
    List.append_nil,run_append] using e

theorem enter (he : Fintype.card E ≤ k) (sz : A.card ≤ m)
    (sh : Short A L) (full : ∀ t : DFA.Table E, Full t A)
    {a : Word} (ha : a ∈ A) (ne : a ≠ []) :
    ∃ B, B ≠ [] ∧ Built (acts A) B ∧ B.length ≤ exitCost k m * L ∧
      ∀ (t : DFA.Table E) x, Inside t A (run t x B) := by
  have avail : (pairs A).Nonempty :=
    ⟨a++a,pairs_mem.mpr ⟨a,ha,a,ha,rfl⟩⟩
  have size : (pairs A).card ≤ m*m := by
    refine le_trans card_image_le ?_
    rw [card_product]
    exact Nat.mul_le_mul sz sz
  obtain ⟨w,n,over,hit⟩ := descent (pairs A) avail size _
    ((Fits.tables he).prod (Fits.state he)).all (potential A) (ready A)
    (fun _ _ => upper_card he _) (fun i _ x y _ => down i x y)
    (fun i _ x _ => drop full i x)
  refine ⟨w.flatten++a,by simp [ne],.cat (pairs_all over) (.letter ha),?_,?_⟩
  · have cost : w.flatten.length ≤ w.length * (2*L) := by
      apply flatten_length_le
      intro z hz
      obtain ⟨f,hf,g,hg,rfl⟩ := pairs_mem.mp (over _ hz)
      simpa only [List.length_append,two_mul] using Nat.add_le_add (sh _ hf) (sh _ hg)
    rw [List.length_append,exitCost,Nat.add_mul,Nat.one_mul,Nat.mul_assoc _ 2,← n]
    exact Nat.add_le_add cost (sh _ ha)
  · intro t x
    obtain ⟨p,q,e,good⟩ := hit (t,x) (mem_univ _)
    subst w
    rw [List.flatten_append,List.append_assoc,run_append]
    exact Inside.keep good (.cat (pairs_all over.right) (.letter ha))

/-- The suffix, its repetition bound and the word itself precede the
universal quantifier over tables. -/
def Prevents (E : Type) (S : Finset Word) (W : Word) :=
  ∀ (t : DFA.Table E) (a : Word), a ∈ S → ∀ x y,
    run t (run t x W) (a++W) = run t (run t y W) (a++W) → run t x W = run t y W

theorem protected_return [Nonempty E] {S : Finset Word} (hk : 0 < k)
    (he : Fintype.card (E × E) ≤ m) (hm : S.card + m ≤ k^2)
    (base : [] ∈ S) (real : ∃ w ∈ S, w ≠ []) (len : Short S L)
    {r : ℕ} (depth : k ≤ 2^r) :
    ∃ W, W ≠ [] ∧ Built (acts S) W ∧ W.length ≤ fullCost k r * L ∧ Prevents E S W := by
  have lifts : m ≤ 2^(2*r) := by
    rw [Nat.mul_comm 2 r,pow_mul]
    exact (by omega : m ≤ k^2).trans (Nat.pow_le_pow_left depth 2)
  obtain ⟨R,A,protect,comp,sz,sh,full⟩ :=
    finish_alphabet (Nat.pow_pos hk) hm he base len lifts
  have here : R ∈ A := by simpa using protect [] base
  obtain ⟨a,ha,nz⟩ := real
  have pairSize := he.trans (by omega : m ≤ k^2)
  obtain ⟨B,hB,b,le,reach⟩ := enter pairSize sz sh full (protect a ha) (by simp [nz])
  refine ⟨R++B,by simp [hB],reuse comp (.cat (.letter here) b),?_,?_⟩
  · rw [List.length_append,fullCost,Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (sh _ here) le
  · intro t s hs x y eq
    have e := reach (pairTable t) (run t x R,run t y R)
    rw [run_pairTable] at e
    have ok : Built (acts A) (s ++ (R++B)) := by
      rw [← List.append_assoc]
      exact .cat (.letter (protect _ hs)) b
    rw [show run t x (R++B) = _ from run_append t x R B,
        show run t y (R++B) = _ from run_append t y R B] at eq ⊢
    exact pair_never_merges e ok eq

end
end WordSeparation.Returns
