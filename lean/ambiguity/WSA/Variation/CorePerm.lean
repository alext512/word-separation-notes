import WSA.Variation.Unary

/-! The cyclic zero sites support a permutation. Derived block relations preserve endpoint uniqueness. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {Q : Type} [Fintype Q] {T : Tab Q} {q m n : ℕ}

omit [Fintype Q] in
theorem cyclic_next {x : Q} (h : x ∈ CyclicSites T) :
    ∃ y : CyclicSites T, T false x y.val := by
  obtain ⟨n,a,g⟩ := h
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨y,e,w⟩ := g
    have r : rp (T false) (n+1) y y := by rw [rp_succ']; exact ⟨x,w,e⟩
    exact ⟨⟨y,_,a,r⟩,e⟩

omit [Fintype Q] in
theorem cyclic_prev {x : Q} (h : x ∈ CyclicSites T) :
    ∃ y : CyclicSites T, T false y.val x := by
  obtain ⟨n,a,g⟩ := h
  cases n with
  | zero => omega
  | succ n =>
    rw [rp_succ'] at g
    obtain ⟨y,w,e⟩ := g
    have r : rp (T false) (n+1) y y := ⟨x,e,w⟩
    exact ⟨⟨y,_,a,r⟩,e⟩

theorem EU.cyclic_perm (e : EU T) :
    ∃ f : Equiv.Perm (CyclicSites T), ∀ i j : CyclicSites T, T false i.val j.val ↔ f i = j := by
  let g (i : CyclicSites T) := Classical.choose (cyclic_next i.property)
  have p (i : CyclicSites T) : T false i.val (g i).val :=
    Classical.choose_spec (cyclic_next i.property)
  have uniq (i j : CyclicSites T) (h : T false i.val j.val) : g i = j :=
    Subtype.ext (e.cyclic_target (m := 1) i.property (g i).property j.property
      (by rw [rp_one]; exact p i) (by rwa [rp_one]))
  have onto : Function.Surjective g := by
    intro i
    obtain ⟨j,h⟩ := cyclic_prev i.property
    exact ⟨j,uniq _ _ h⟩
  let f := Equiv.ofBijective g ((Finite.surjective_iff_bijective).mp onto)
  exact ⟨f,fun i j => ⟨uniq i j,by rintro rfl; exact p _⟩⟩

theorem cyclic_power (e : EU T) {f : Equiv.Perm (CyclicSites T)}
    (h : ∀ i j : CyclicSites T, T false i.val j.val ↔ f i = j) (n : ℕ)
    (i j : CyclicSites T) :
    Path T (zeroRun n) i.val j.val ↔ (f^n) i = j := by
  have step (i : CyclicSites T) : T false i.val (f i).val := (h i _).mpr rfl
  have g : ∀ i : CyclicSites T, rp (T false) n i.val ((f^n) i).val := by
    induction n with
    | zero => intro i; rfl
    | succ n ih =>
      intro i
      rw [pow_succ,Perm.mul_apply]
      exact ⟨_,step i,ih _⟩
  rw [zero_walk]
  exact ⟨fun a => Subtype.ext (e.cyclic_target i.property ((f^n) i).property j.property (g i) a),
    by rintro rfl; exact g i⟩

def derived (T : Tab Q) (S : Set Q) (B : Bool → Word) : Tab S :=
  fun b i j => Path T (B b) i.val j.val

theorem derived_le (T : Tab Q) (S : Set Q) (B : Bool → Word) (w : Word) (i j : S) :
    val (derived T S B) w i j ≤ val T (w.flatMap B) i.val j.val := by
  induction w generalizing i with
  | nil =>
    by_cases h : i = j <;> simp [Matrix.one_apply,h]
  | cons b w ih =>
    rw [val_cons,List.flatMap_cons,val_append,Matrix.mul_apply,Matrix.mul_apply]
    apply sum_inject_le Subtype.val Subtype.val_injective
    intro z
    apply Nat.mul_le_mul _ (ih z)
    rw [indic_apply,derived]
    split
    · exact (support _ _ _ _).mpr (by assumption)
    · exact Nat.zero_le _

theorem EU.derived (e : EU T) (S : Set Q) (B : Bool → Word) : EU (WSA.derived T S B) :=
  fun w i j => (derived_le T S B w i j).trans (e _ _ _)

end
end WSA
