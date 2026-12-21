import WSA.Mean.Determinant

/-! Finite enumeration of vertex-simple paths with prescribed endpoints, including the empty edge path. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Mean

variable {Q : Type} [Fintype Q] [DecidableEq Q] {i j : Q} {xs : List Q} {n : ℕ}

def Clean (i j : Q) (xs : List Q) : Prop :=
  xs.head? = some i ∧ xs.getLast? = some j ∧ xs.Nodup

def prefixVertex (i : Q) (ys : List (Rest i)) : List Q := i :: ys.map Subtype.val

def simplePaths : (n : ℕ) → {Q : Type} → [Fintype Q] → [DecidableEq Q] →
    Q → Q → Finset (List Q)
  | 0, _, _, _, _, _ => ∅
  | n+1, _, _, _, i, j =>
    if h : j=i then {[i]}
    else univ.biUnion fun k : Rest i =>
      (simplePaths n k (⟨j,h⟩ : Rest i)).image (prefixVertex i)

omit [Fintype Q] [DecidableEq Q] in
theorem prefix_inj (i : Q) : Function.Injective (prefixVertex i) := by
  intro u v e
  exact List.map_injective_iff.mpr Subtype.val_injective (List.cons.inj e).2

omit [Fintype Q] [DecidableEq Q] in
theorem lift_tail (h : i ∉ xs) : ∃ t : List (Rest i), t.map Subtype.val = xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons a t ih =>
    simp only [List.mem_cons,not_or] at h
    obtain ⟨z,rfl⟩ := ih h.2
    exact ⟨⟨a,Ne.symm h.1⟩::z,rfl⟩

omit [Fintype Q] [DecidableEq Q] in
theorem clean_diag : Clean i i xs ↔ xs = [i] := by
  cases xs with
  | nil => simp [Clean]
  | cons a t =>
    cases t with
    | nil => simp [Clean]
    | cons b t =>
      simp only [Clean,List.head?_cons,Option.some.injEq,List.getLast?_cons_cons,
        List.nodup_cons]
      constructor
      · rintro ⟨rfl,z,n,_⟩
        exact False.elim (n (List.mem_of_getLast? z))
      · intro e
        simp at e

omit [Fintype Q] [DecidableEq Q] in
theorem clean_prefix (i : Q) (j k : Rest i) (t : List (Rest i))
    (h : t.head? = some k) :
    Clean i j.val (prefixVertex i t) ↔ Clean k j t := by
  cases t with
  | nil => simp at h
  | cons a t =>
    simp only [List.head?_cons,Option.some.injEq] at h
    subst a
    have z : i ∉ (k::t).map Subtype.val := by
      intro hi
      obtain ⟨x,_,e⟩ := List.mem_map.mp hi
      exact x.property e
    have nod : (prefixVertex i (k::t)).Nodup ↔ (k::t).Nodup := by
      rw [prefixVertex,List.nodup_cons,List.nodup_map_iff Subtype.val_injective]
      exact and_iff_right z
    rw [Clean,Clean,nod]
    simp only [prefixVertex,List.head?_cons,true_and]
    rw [List.map_cons,List.getLast?_cons_cons,← List.map_cons,List.getLast?_map]
    cases (k::t).getLast? <;> simp [Subtype.ext_iff]

theorem mem_simplePaths :
    xs ∈ simplePaths n i j ↔ xs.length ≤ n ∧ Clean i j xs := by
  induction n generalizing Q with
  | zero =>
    rw [simplePaths]
    cases xs <;> simp [Clean]
  | succ n ih =>
    rw [simplePaths]
    split
    next e =>
      subst j
      rw [mem_singleton,clean_diag]
      exact ⟨fun g => ⟨by simp [g],g⟩,And.right⟩
    next e =>
      let J : Rest i := ⟨j,e⟩
      simp only [mem_biUnion,mem_univ,true_and,mem_image]
      constructor
      · rintro ⟨k,t,m,rfl⟩
        obtain ⟨l,c⟩ := ih.mp m
        exact ⟨by simpa [prefixVertex] using l,(clean_prefix i J k t c.1).mpr c⟩
      · rintro ⟨l,c⟩
        cases xs with
        | nil => simp [Clean] at c
        | cons a u =>
          have eq : a = i := Option.some.inj c.1
          subst a
          obtain ⟨t,rfl⟩ := lift_tail (List.nodup_cons.mp c.2.2).1
          cases t with
          | nil => exact False.elim (e (Option.some.inj c.2.1).symm)
          | cons k t =>
            refine ⟨k,k::t,ih.mpr ⟨?_,(clean_prefix i J k (k::t) rfl).mp c⟩,rfl⟩
            simpa using l

end Mean

end
end WSA
