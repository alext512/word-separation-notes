import WSA.Transport.Sparse

/-! Mobility at every weight. Routing the outside zeros covers dense vectors too. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Transport

open Finset

variable {q k a b : ℕ} {S R D E : Finset ℕ} {N : Tab ℕ} {w : Word}

structure Maps (N : Tab ℕ) (w : Word) (D E : Finset ℕ) : Prop where
  forward : ∀ i ∈ D, ∃ j ∈ E, Rigid N w i j
  backward : ∀ j ∈ E, ∃ i ∈ D, Rigid N w i j

theorem Maps.sdiff (m : Maps N w D E) (g : Maps N w S R) : Maps N w (D \ S) (E \ R) := by
  constructor
  · intro i hi
    obtain ⟨d,s⟩ := mem_sdiff.mp hi
    obtain ⟨j,e,h⟩ := m.forward _ d
    refine ⟨j,mem_sdiff.mpr ⟨e,?_⟩,h⟩
    intro r
    obtain ⟨i',t,p⟩ := g.backward _ r
    exact s ((h.into i' p.path) ▸ t)
  · intro j hj
    obtain ⟨e,r⟩ := mem_sdiff.mp hj
    obtain ⟨i,d,h⟩ := m.backward _ e
    refine ⟨i,mem_sdiff.mpr ⟨d,?_⟩,h⟩
    intro s
    obtain ⟨j',t,p⟩ := g.forward _ s
    exact r ((h.out.unique p.path) ▸ t)

theorem Maps.add {X Y : Set ℕ} (m : Maps N w D E) (t : Tight N w X Y) :
    Tight N w (X ∪ ↑D) (Y ∪ ↑E) := by
  apply Tight.of_survival
  · rw [after_union,t.out]
    congr 1
    ext j
    constructor
    · rintro ⟨i,d,p⟩
      obtain ⟨j',e,h⟩ := m.forward i d
      rwa [h.out.unique p]
    · intro e
      obtain ⟨i,d,h⟩ := m.backward j e
      exact ⟨i,d,h.path⟩
  · intro i hi
    obtain ⟨j,hj,p⟩ := t.survives _ (fun h => hi (.inl h))
    refine ⟨j,?_,p⟩
    rintro (g|e)
    · exact hj g
    obtain ⟨x,d,h⟩ := m.backward _ e
    exact hi (.inr (by rwa [h.into _ p]))

def sites (k a : ℕ) := range k \ Ico a (a+6)

theorem mem_sites (i : ℕ) : i ∈ sites k a ↔ i < k ∧ Away a i := by
  simp only [sites,mem_sdiff,mem_range,mem_Ico,Away]
  omega

theorem sites_card (ha : a+6 ≤ k) : (sites k a).card = k-6 := by
  have sub : Ico a (a+6) ⊆ range k := fun _ h => mem_range.mpr
    (lt_of_lt_of_le (mem_Ico.mp h).2 ha)
  rw [sites,card_sdiff sub,card_range,Nat.card_Ico,Nat.add_sub_cancel_left]

theorem Isolated.work (h : Isolated N w a b) (p : Pins N k w) :
    Maps N w (sites k a) (sites k b) := by
  constructor
  · intro i hi
    obtain ⟨l,a'⟩ := (mem_sites i).mp hi
    obtain ⟨j,b',r⟩ := h.forward _ a'
    exact ⟨j,(mem_sites _).mpr ⟨p.inside l r.path,b'⟩,r⟩
  · intro j hj
    obtain ⟨l,b'⟩ := (mem_sites j).mp hj
    obtain ⟨i,a',r⟩ := h.backward _ b'
    exact ⟨i,(mem_sites _).mpr ⟨p.rev.inside l r.rev.path,a'⟩,r⟩

theorem few (hk : 11 ≤ k) (h : k ≤ q) (la : a+6 ≤ k) (lb : b+6 ≤ k)
    (d : D ⊆ sites k a) (e : E ⊆ sites k b) (same : D.card = E.card) (room : D.card+8 ≤ k) :
    ∃ w, List.length w ≤ cost q ∧ Pins (binaryTable q) k w ∧
      Isolated (binaryTable q) w a b ∧ Tight (binaryTable q) w (flag a) (flag b) ∧
      Maps (binaryTable q) w D E := by
  let z : ↥D ≃ ↥E := Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,same])
  let u (i : D) := i.val
  let v (i : D) := (z i).val
  have t : Fintype.card ↥D + 8 ≤ k := by rwa [Fintype.card_coe]
  obtain ⟨w,l,iso,p,r,g⟩ := carry_pinned hk h t la lb (u := u) (v := v)
    (fun i => (mem_sites _).mp (d i.property)) (fun i => (mem_sites _).mp (e (z i).property))
    Subtype.val_injective (Subtype.val_injective.comp z.injective)
  refine ⟨w,l,p,iso,r,?_,?_⟩
  · intro i hi
    exact ⟨_,(z ⟨i,hi⟩).property,g ⟨i,hi⟩⟩
  · intro j hj
    let i := z.symm ⟨j,hj⟩
    refine ⟨_,i.property,?_⟩
    simpa [i,v,u] using g i

theorem every_weight (hk : 11 ≤ k) (h : k ≤ q) (la : a+6 ≤ k) (lb : b+6 ≤ k)
    (d : D ⊆ sites k a) (e : E ⊆ sites k b) (same : D.card = E.card) :
    ∃ w, List.length w ≤ cost q ∧ Pins (binaryTable q) k w ∧
      Isolated (binaryTable q) w a b ∧ Tight (binaryTable q) w (flag a) (flag b) ∧
      Maps (binaryTable q) w D E := by
  by_cases room : D.card+8 ≤ k
  · exact few hk h la lb d e same room
  have eq : (sites k a \ D).card = (sites k b \ E).card := by
    rw [card_sdiff d, card_sdiff e, sites_card la, sites_card lb, same]
  have low : (sites k a \ D).card + 8 ≤ k := by
    rw [card_sdiff d,sites_card la]
    omega
  obtain ⟨w,l,p,i,t,m⟩ := few hk h la lb sdiff_subset sdiff_subset eq low
  have r := (i.work p).sdiff m
  rw [sdiff_sdiff_eq_self d,sdiff_sdiff_eq_self e] at r
  exact ⟨w,l,p,i,t,r⟩

theorem mobility (hk : 11 ≤ k) (h : k ≤ q) (s : Within k S) (t : Within k R)
    (ms : Marked k S) (mt : Marked k R) (same : S.card = R.card) :
    ∃ w, List.length w ≤ cost q ∧ Pins (binaryTable q) k w ∧
      Tight (binaryTable q) w ↑S ↑R := by
  obtain ⟨a,F,la,sa,ha,ea⟩ := ms.split s
  obtain ⟨b,G,lb,sb,hb,eb⟩ := mt.split t
  have d : F ⊆ sites k a := fun i m => (mem_sites _).mpr (ha i m)
  have e : G ⊆ sites k b := fun i m => (mem_sites _).mpr (hb i m)
  obtain ⟨w,l,p,_,r,m⟩ := every_weight hk h la lb d e (by omega)
  exact ⟨w,l,p,by rw [ea,eb]; exact m.add r⟩

end Transport

end
end WSA
