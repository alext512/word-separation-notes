import WSA.Journey.Growth

/-! Exhaustion of all admissible vectors, no skipped weights and the last weight six. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Journey

open Transport

variable {q k m : ℕ} {X : Fin m → Finset ℕ} {i j : Fin m}

structure Sorted (k : ℕ) (X : Fin m → Finset ℕ) : Prop where
  good : ∀ i, Good k (X i)
  order : ∀ i j, i < j → (X j).card ≤ (X i).card ∧ ¬ X i ⊆ X j

theorem Sorted.inj (p : Sorted k X) : Function.Injective X := by
  intro i j e
  rcases lt_trichotomy i j with l|l|l
  · exact False.elim ((p.order _ _ l).2 (by rw [e]))
  · exact l
  · exact False.elim ((p.order _ _ l).2 (by rw [e]))

theorem Sorted.monotone (p : Sorted k X) (l : i ≤ j) : (X j).card ≤ (X i).card := by
  rcases eq_or_lt_of_le l with rfl|a
  · exact le_rfl
  · exact (p.order _ _ a).1

theorem Sorted.cover (p : Sorted k X) (c : m = mCount k) (A : Finset ℕ) (a : Good k A) :
    ∃! i, X i = A := by
  let f : Fin m → ↥(masks k) := fun i => ⟨X i,mem_masks.mpr (p.good i)⟩
  have inj : Function.Injective f := fun _ _ e => p.inj (congrArg Subtype.val e)
  have size : Fintype.card (Fin m) = Fintype.card ↥(masks k) := by
    rw [Fintype.card_coe,Fintype.card_fin]; exact c
  obtain ⟨i,e⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,size⟩).surjective
    ⟨A,mem_masks.mpr a⟩
  have eq : X i = A := congrArg Subtype.val e
  exact ⟨i,eq,fun j a => p.inj (a.trans eq.symm)⟩

theorem Sorted.next (p : Sorted k X) (c : m = mCount k) (s : i.val+1 = j.val) :
    (X i).card ≤ (X j).card + 1 := by
  by_contra! e
  have a := (p.good j).lo
  have b := (p.good i).hi
  obtain ⟨Z,g,u⟩ := weight (show 6 ≤ (X j).card+1 by omega) (by omega : (X j).card+1+6 ≤ k)
  obtain ⟨r,t,_⟩ := p.cover c Z g
  rw [← t] at u
  by_cases le : r ≤ i
  · have := p.monotone le
    omega
  · have := p.monotone (show j ≤ r by omega)
    omega

theorem Sorted.last (p : Sorted k X) (c : m = mCount k) (hk : 12 ≤ k) (s : i.val+1 = m) :
    (X i).card = 6 := by
  obtain ⟨Z,g,u⟩ := weight (show 6 ≤ 6 by decide) (by omega : 6+6 ≤ k)
  obtain ⟨r,t,_⟩ := p.cover c Z g
  rw [← t] at u
  have := p.monotone (show r ≤ i by omega)
  have := (p.good i).lo
  omega

theorem Sorted.start (p : Sorted k X) (c : m = mCount k) (hk : 12 ≤ k) (s : i.val = 0) :
    (X i).card + 6 = k := by
  obtain ⟨Z,g,u⟩ := weight (show 6 ≤ k-6 by omega) (by omega : k-6+6 ≤ k)
  obtain ⟨r,t,_⟩ := p.cover c Z g
  rw [← t] at u
  have := p.monotone (show i ≤ r by omega)
  have := (p.good i).hi
  omega

theorem Sorted.step (p : Sorted k X) (c : m = mCount k) (hk : 12 ≤ k) (h : k ≤ q)
    (s : i.val+1 = j.val) :
    Travel (binaryTable q) k q 3 ↑(X i) ↑(X j) :=
  next_vector hk h (p.good i) (p.good j) (p.monotone (by omega)) (p.next c s)

end Journey

end
end WSA
