import WSA.Deterministic.Minimum
import WSA.Variation.Bridge

/-! A restricted reversed deterministic machine acts by permutations. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {Q : Type} {T : Tab Q} {u v w : Word} {x y z : Q} {q t : ℕ}

def CoDet (T : Tab Q) : Prop :=
  ∀ b x y z, T b x z → T b y z → x = y

theorem CoDet.path (h : CoDet T) (p : Path T w x z) (r : Path T w y z) : x = y := by
  induction w generalizing x y with
  | nil => exact Eq.trans p (Eq.symm r)
  | cons b w ih =>
    obtain ⟨i,a,s⟩ := p
    obtain ⟨j,d,k⟩ := r
    have := ih s k
    subst j
    exact h b x y i a d

theorem backwards_co (D : Table Q) : CoDet (backwards D) :=
  fun _ _ _ _ a b => Eq.trans (Eq.symm a) b

theorem CoDet.inside (h : CoDet T) (S : Set Q) : CoDet (WSA.inside T S) :=
  fun b _ _ _ a c => Subtype.ext (h b _ _ _ a c)

theorem CoDet.spaces (h : CoDet T) (s : ℕ) : CoDet (WSA.spaces T s) :=
  fun _ _ _ _ a c => Subtype.ext (h.path a c)

theorem trace_path (r : Runs T w x y) : Path T w x y := by
  induction w generalizing x with
  | nil => exact (show PLift (x = y) from r).down
  | cons b w ih =>
    rw [Runs] at r
    exact ⟨r.1,r.2.1.down,ih r.2.2⟩

theorem CoDet.unique (h : CoDet T) (w : Word) (i j : Q) : Subsingleton (Runs T w i j) := by
  induction w generalizing i with
  | nil => rw [Runs]; infer_instance
  | cons b w ih =>
    rw [Runs]
    constructor
    rintro ⟨x,hx,s⟩ ⟨y,hy,r⟩
    have e := h.path (trace_path s) (trace_path r)
    subst y
    have : s = r := (ih x).elim _ _
    subst r
    rw [Subsingleton.elim hx hy]

theorem CoDet.eu [Fintype Q] (h : CoDet T) : EU T := EU.of_unique h.unique

theorem DetOn.outside (d : DetOn T w) (b : Bool) (a : ¬ RowLive T w x) :
    d.machine b x = x := by rw [machine,dif_neg a]

theorem DetOn.inj (d : DetOn T w) (h : CoDet T) (b : Bool) :
    Function.Injective (d.machine b) := by
  intro i j e
  by_cases a : RowLive T w i
  · obtain ⟨l,m⟩ := d.next b a
    rw [e] at l m
    by_cases c : RowLive T w j
    · exact h.path l (d.next b c).1
    rw [d.outside b c] at m
    exact False.elim (c m)
  · rw [d.outside b a] at e
    by_cases c : RowLive T w j
    · exact False.elim (a (e.symm ▸ (d.next b c).2))
    exact e.trans (d.outside b c)

theorem front_perm [Fintype Q] (r : Restriction q t w) (g : PermAction (Fin q) u v)
    (size : Fintype.card Q ≤ q) (st : Strong T) (h : CoDet T) (s : RotorClass T t) :
    Path T (frontWord w u) = Path T (frontWord w v) := by
  have d := r.det size st h.eu s
  funext x y
  apply propext
  rw [d.compute,d.compute,g.down size d.machine (d.inj h) x]

def CoRotor (q t : ℕ) (u v : Word) :=
  ∀ (Q : Type) [Fintype Q], Fintype.card Q ≤ q →
    ∀ T : Tab Q, CoDet T → RotorClass T t → Path T u = Path T v

theorem co_identity (r : Restriction q t w) (g : PermAction (Fin q) u v) :
    CoRotor q t
      (forward q (frontWord w u) (frontWord w v) (frontWord w u))
      (forward q (frontWord w u) (frontWord w v) (frontWord w v)) := by
  intro Q _ size T h s
  apply LocalLE.forward _ size
  apply local_of_scc
  intro x
  exact le_of_eq (front_perm r g ((card_inside _).trans size) (strong_scc T x)
    (h.inside _) (s.component x))

theorem CoRotor.reverse {s : ℕ} (g : CoRotor q t u v) (flat : Flattens q t s) (l : q ≤ s) :
    EqualAction (Fin q) (spaceWord s u).reverse (spaceWord s v).reverse := by
  intro D i
  have h := backwards_co D
  have a : Fintype.card (Fin q) ≤ q := by simp
  have r := g _ ((card_inside _).trans a) _ (h.spaces s) (spaces_class a h.eu flat)
  have e := space_paths h.eu (a.trans l) r
  apply (backwards_path _ _ _ _).mp
  rw [e]
  exact (backwards_path _ _ _ _).mpr rfl

end
end WSA
