import WSA.Variation.Front

/-! Passing to a component respects every rotation orbit and its least period. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {Q : Type} [Fintype Q] {T : Tab Q} {f : Equiv.Perm Q} {q t : ℕ} {u v w : Word}

omit [Fintype Q] in
theorem Spins.reach (s : Spins T f) {i j : Q} (h : j ∈ orbit f i) : Reach T i j := by
  obtain ⟨n,rfl⟩ := h
  induction n with
  | zero => exact Reach.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ⟨[false],by rw [path_bit]; exact (s _ _).mpr rfl⟩

theorem Spins.scc (s : Spins T f) (x : Q) {i j : Q} (r : i ∈ SCC T x)
    (h : j ∈ orbit f i) : j ∈ SCC T x :=
  ⟨r.1.trans (s.reach h),(s.reach ((orbit_comm _ _ _).mp h)).trans r.2⟩

theorem RotorClass.component (r : RotorClass T t) (x : Q) :
    RotorClass (inside T (SCC T x)) t := by
  obtain ⟨f,s,p,R,le,cov⟩ := r
  let S := SCC T x
  have stable (i : Q) : i ∈ S ↔ f i ∈ S :=
    ⟨fun h => s.scc x h ⟨1,rfl⟩,fun h => s.scc x h (by rw [orbit_next]; exact orbit_self _ _)⟩
  let g : Equiv.Perm S := Equiv.subtypeEquiv f stable
  have step (i : S) : (g i).val = f i.val := rfl
  have it (n : ℕ) (i : S) : (g^[n] i).val = f^[n] i.val := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',step,ih,Function.iterate_succ_apply']
  have mov (i : S) (h : g i ≠ i) : f i.val ≠ i.val :=
    fun d => h (Subtype.ext ((step i).trans d))
  refine ⟨g,fun i j => (s i.val j.val).trans ⟨fun a => Subtype.ext a,fun a => congrArg Subtype.val a⟩,
    fun i m => ?_,R.subtype (· ∈ S),?_,?_⟩
  · have eq : Function.minimalPeriod g i = Function.minimalPeriod f i.val := by
      apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
      intro n
      change g^[n] i = i ↔ f^[n] i.val = i.val
      rw [← it]
      exact Subtype.val_injective.eq_iff.symm
    rw [eq]
    exact p _ (mov i m)
  · rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans le
  · intro i m
    obtain ⟨j,l,h⟩ := cov _ (mov i m)
    have k : j ∈ S := s.scc x i.property ((orbit_comm _ _ _).mp h)
    obtain ⟨n,b⟩ := h
    exact ⟨⟨j,k⟩,by simpa using l,n,Subtype.ext ((it n _).trans b)⟩

def AgreeRotor (q t : ℕ) (u v : Word) :=
  ∀ (Q : Type) [Fintype Q], Fintype.card Q ≤ q →
    ∀ T : Tab Q, EU T → RotorClass T t → Path T u = Path T v

theorem rotor_identity (h : Restriction q t w) (id : EqualAction (Fin q) u v) :
    AgreeRotor q t
      (forward q (frontWord w u) (frontWord w v) (frontWord w u))
      (forward q (frontWord w u) (frontWord w v) (frontWord w v)) := by
  intro Q _ size T e s
  apply LocalLE.forward _ size
  apply local_of_scc
  intro x
  exact le_of_eq (front_paths h id ((card_inside _).trans size) (strong_scc T x)
    (e.inside _) (s.component x))

theorem expand_bound (hq : 2 ≤ q) : PowerBound q (expand q) 7 := by
  have b := PowerBound.base q
  have d := PowerBound.two hq
  exact ((d.mul (b.pow 2)).inc hq).mul ((d.mul b).inc hq)

theorem one_rotation (hq : 2 ≤ q) (ht : t ≤ q) :
    ∃ x y, Balanced x y ∧ x ≠ y ∧ x.length ≤ hT q * q^(56*(t+1)) ∧ AgreeRotor q t x y := by
  obtain ⟨w,_,b,r⟩ := simultaneous_restriction hq ht
  obtain ⟨u,v,p,g⟩ := balanced_hT q
  have a := p.toBalanced.front w
  refine ⟨_,_,a.forward q,forward_ne (fun e => p.diff (front_injective w e)) q,?_,
    rotor_identity r g⟩
  rw [len_forward q a.len,front_len,p.left]
  have h : PowerBound q w.length (46*(t+1)) := b
  have v := PowerBound.two hq
  have cost := (expand_bound hq).mul ((v.mul (h.inc hq)).add
    (h.raiseBy hq (by omega)) hq)
  calc
    _ ≤ expand q * (2*hT q*(w.length+1) + hT q*w.length) := Nat.mul_le_mul_left _
      (Nat.add_le_add le_rfl (Nat.le_mul_of_pos_left _ (hT_pos _)))
    _ = hT q * (expand q * (2*(w.length+1)+w.length)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (cost.raiseBy hq (by omega))

end
end WSA
