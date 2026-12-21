import WSA.Prime.Colors
import WSA.Prime.Family

/-! A smallest escape, in the absence of an immediate join, adds at most one point per cycle. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Jordan

variable {p m : ℕ} [Fact p.Prime] {Q : Type} [Fintype Q] [DecidableEq Q]
  {C H : Set (Perm Q)} {x y : Q} {g : Perm Q}

def Sparse (p : ℕ) (H : Set (Perm Q)) (g : Perm Q) : Prop :=
  ∀ i : ZMod p, i ≠ 0 → ¬ Overlap g (newSites H g) i

theorem Sparse.card (s : Sparse p H g) (ord : g^p = 1) (bound : g.support.card ≤ m*p) :
    (newSites H g).card ≤ m :=
  spaced ord bound (fun j n _ a b => s j n ⟨_,a,b⟩)

theorem Family.escape_exists (h : Family p m C) (l : Linked C x y)
    (n : ¬ Linked H x y) : ∃ g ∈ C, Escapes p H x g := by
  by_contra! e
  have inv : Invariant C (fun z => z ∈ area H x) :=
    fun a i => no_escape (h.order _ i) (e a i)
  exact n (mem_area.mp ((l _ inv).mp (self_area _ _)))

omit [Fact p.Prime] in
theorem least_cost {α : Type} (P : α → Prop) (f : α → ℕ) (ne : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → f a ≤ f b := by
  have u : ∃ n, ∃ a, P a ∧ f a = n := by
    obtain ⟨a,h⟩ := ne
    exact ⟨_,_,h,rfl⟩
  obtain ⟨a,h,w⟩ := Nat.find_spec u
  exact ⟨a,h,fun b k => w.trans_le (Nat.find_min' u ⟨_,k,rfl⟩)⟩

theorem Family.escape_sparse (h : Family p m C) (sub : H ⊆ C) (i : g ∈ C)
    (u : x ∈ used H) (e : Escapes p H x g) (avoid : ¬ Joins p H x g)
    (minimal : ∀ a ∈ C, Escapes p H x a → (newSites H g).card ≤ (newSites H a).card) :
    Sparse p H g := by
  obtain ⟨v,hv,w,hw,along⟩ := e
  have moved := along.moves (fun t => hw (t ▸ hv))
  have cover (j : ZMod p) : rot g j v ∈ area H x ∨ rot g j v ∈ newSites H g := by
    refine or_iff_not_imp_left.mpr fun k => mem_sdiff.mpr
      ⟨(rot_support _ _ _).mpr (Perm.mem_support.mpr moved),?_⟩
    exact fun a => avoid ⟨_,hv,_,mem_sdiff.mpr ⟨a,k⟩,j,rfl⟩
  have order := h.order _ i
  by_contra! bad
  unfold Sparse at bad
  push_neg at bad
  obtain ⟨j,ne,⟨z,hz,b⟩,d⟩ := paired_shift order (h.bound _ i) h.odd
    (h.few.trans_le (h.large sub u)) bad cover
  let f := rot g j
  have small (a : Perm Q) (t : a ∈ H) : ¬ Escapes p H x (f*a*f⁻¹) :=
    fun v => not_lt.mpr (minimal _ (h.power i j (sub t)) v) (cheaper t d)
  have inv : Invariant H (fun x' => f x' ∈ area H x) := by
    intro a t s
    have q := no_escape (h.order _ (h.power i j (sub t))) (small a t) (f s)
    simpa [f] using q
  have closed (a : Q) (t : a ∈ area H x) : f a ∈ area H x :=
    (((mem_area.mp hz).symm.trans (mem_area.mp t)) _ inv).mp b
  obtain ⟨l,rfl⟩ := along
  obtain ⟨n,s⟩ := rot_sweep order ne l
  apply hw
  rw [← s]
  clear s
  change (f^n) v ∈ area H x
  induction n with
  | zero => exact hv
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply]
    exact closed _ ih

theorem Family.thin_escape (h : Family p m C) (sub : H ⊆ C)
    (u : x ∈ used H) (l : Linked C x y) (n : ¬ Linked H x y)
    (avoid : ∀ a ∈ C, ¬ Joins p H x a) :
    ∃ g ∈ C, Escapes p H x g ∧ Sparse p H g := by
  obtain ⟨a,⟨t,e⟩,small⟩ := least_cost (fun g => g ∈ C ∧ Escapes p H x g)
    (fun g => (newSites H g).card) (h.escape_exists l n)
  exact ⟨_,t,e,h.escape_sparse sub t u e (avoid _ t) (fun b i r => small b ⟨i,r⟩)⟩

end Jordan

end
end WSA
