import WSA.Variation.Identity

/-! Balanced injective block codings, including the unequal zero-run blocks. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {x y : Word} {s : ℕ}

theorem flat_cost (B : Bool → Word) (g : Word → ℕ)
    (nil : g [] = 0) (cat : ∀ u v, g (u++v) = g u + g v) (x : Word) :
    g (x.flatMap B) = x.count false * g (B false) + x.count true * g (B true) := by
  induction x with
  | nil => simp [nil]
  | cons b x ih =>
    rw [List.flatMap_cons,cat,ih]
    cases b <;> simp [List.count_cons,Nat.succ_mul] <;> omega

theorem flat_len (B : Bool → Word) (x : Word) :
    (x.flatMap B).length = x.count false * (B false).length + x.count true * (B true).length :=
  flat_cost B List.length rfl (fun _ _ => List.length_append) x

theorem flat_le (B : Bool → Word) (bound : ∀ b, (B b).length ≤ s) (x : Word) :
    (x.flatMap B).length ≤ x.length * s := by
  induction x with
  | nil => simp
  | cons b x ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (bound b)

theorem Balanced.flat (a : Balanced x y) (B : Bool → Word) :
    Balanced (x.flatMap B) (y.flatMap B) := by
  refine ⟨by rw [flat_len,flat_len,a.counts,a.counts],fun i => ?_⟩
  have g := flat_cost B (List.count i) (by simp) (fun _ _ => List.count_append)
  rw [g,g,a.counts,a.counts]

def frontCode (w : Word) (b : Bool) : Word := w ++ [b]

def frontWord (w x : Word) := x.flatMap (frontCode w) ++ w

theorem front_len (w x : Word) :
    (frontWord w x).length = x.length * (w.length+1) + w.length := by
  induction x with
  | nil => simp [frontWord]
  | cons b x ih =>
    simp only [frontWord,List.flatMap_cons,frontCode,List.length_append,List.length_singleton,
      List.length_cons,List.length_nil,Nat.succ_mul] at ih ⊢
    omega

theorem front_injective (w : Word) : Function.Injective (frontWord w) := by
  have g (a b : Word) (h : a.flatMap (frontCode w) = b.flatMap (frontCode w)) : a = b := by
    induction a generalizing b with
    | nil => cases b <;> simp [frontCode] at *
    | cons i a ih =>
      cases b with
      | nil => simp [frontCode] at h
      | cons j b =>
        rw [List.flatMap_cons,List.flatMap_cons,frontCode,frontCode,
          List.append_assoc,List.append_assoc] at h
        have m := List.append_cancel_left h
        rw [List.singleton_append,List.singleton_append,List.cons.injEq] at m
        rw [m.1,ih _ m.2]
  exact fun a b h => g a b (List.append_cancel_right h)

theorem Balanced.front (a : Balanced x y) (w : Word) :
    Balanced (frontWord w x) (frontWord w y) :=
  (a.flat _).cat (Balanced.refl w)

def zeroRun (s : ℕ) : Word := List.replicate s false

@[simp] theorem zeroRun_len (s : ℕ) : (zeroRun s).length = s := List.length_replicate

def spaceCode (s : ℕ) : Bool → Word
  | false => zeroRun s
  | true => zeroRun s ++ [true] ++ zeroRun s

def spaceWord (s : ℕ) (x : Word) := zeroRun s ++ x.flatMap (spaceCode s) ++ zeroRun s

theorem space_le (s : ℕ) (x : Word) :
    (spaceWord s x).length ≤ s + x.length * (2*s+1) + s := by
  simp only [spaceWord,List.length_append,zeroRun_len]
  exact Nat.add_le_add (Nat.add_le_add le_rfl
    (flat_le _ (by intro b; cases b <;> simp [spaceCode] <;> omega) x)) le_rfl

theorem after_false (pos : 0 < s) (x z : Word) : x.flatMap (spaceCode s) ≠ true::z := by
  cases s with
  | zero => omega
  | succ s =>
    cases x with
    | nil => simp
    | cons b x => cases b <;> simp [spaceCode,zeroRun,List.replicate_succ]

theorem space_flat_injective (pos : 0 < s) :
    Function.Injective (fun w : Word => w.flatMap (spaceCode s)) := by
  intro u v e
  change u.flatMap (spaceCode s) = v.flatMap (spaceCode s) at e
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v => cases b <;> simp [spaceCode,zeroRun,pos.ne'] at e
  | cons b u ih =>
    cases v with
    | nil => cases b <;> simp [spaceCode,zeroRun,pos.ne'] at e
    | cons c v =>
      rw [List.flatMap_cons,List.flatMap_cons] at e
      by_cases h : b=c
      · subst c
        rw [ih (List.append_cancel_left e)]
      · cases b <;> cases c <;> try contradiction
        · simp only [spaceCode,List.append_assoc,List.singleton_append] at e
          exact False.elim (after_false pos _ _ (List.append_cancel_left e))
        · simp only [spaceCode,List.append_assoc,List.singleton_append] at e
          exact False.elim (after_false pos _ _ (List.append_cancel_left e.symm))

theorem space_injective (pos : 0 < s) : Function.Injective (spaceWord s) :=
  fun _ _ e => space_flat_injective pos (List.append_cancel_left (List.append_cancel_right e))

theorem Balanced.space (a : Balanced x y) (s : ℕ) :
    Balanced (spaceWord s x) (spaceWord s y) := (a.flat _).frame _ _

end
end WSA
