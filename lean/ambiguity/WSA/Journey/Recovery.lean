import WSA.Journey.Erasure

/-! The bridge back from every possible survivor and the final exchange of 0 with 11. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Journey

open Transport

variable {q k i j : ℕ} {S : Finset ℕ} {w u : Word}

theorem recovery (hk : 14 ≤ k) (h : k ≤ q) :
    ∃ v, List.length v ≤ (2*k)*cost q ∧
      Pins (binaryTable q) k v ∧
      Finish (binaryTable q) k 0 ↑lastSix (erasure q ++ v ++ H q k) := by
  obtain ⟨_,pe,t,e⟩ := erase hk h
  obtain ⟨_,ph,a⟩ := collection (by omega : 6 ≤ k) h
  obtain ⟨y,hy,py⟩ := (show 0 ∈ after (binaryTable q) (H q k) (work k) by rw [a]; exact rfl)
  obtain ⟨s,m,c⟩ := survivor_shape hk
  obtain ⟨v,l,p,r⟩ := grow_rev (by omega : 12 ≤ k) h (show y < k from hy) s m
    (by omega) c.le
  have back : WSA.back (binaryTable q) v.reverse {y} = ↑(survivors k) := by
    rw [back_rev,List.reverse_reverse,r]
  refine ⟨v.reverse,by simpa using l,p.rev,(pe.cat p.rev).cat ph,?_⟩
  intro i hi j
  rw [path_append,path_append]
  constructor
  · rintro ⟨z,⟨x,g,b⟩,d⟩
    constructor
    · intro m
      have t' : x ∈ after (binaryTable q) (erasure q) ↑lastSix := ⟨i,m,g⟩
      rw [t.out] at t'
      exact t'
    · have lz := p.rev.inside (pe.inside hi g) b
      exact show j ∈ ({0} : Set ℕ) from
        a ▸ (show j ∈ after (binaryTable q) (H q k) (work k) from ⟨z,lz,d⟩)
  · rintro ⟨a,rfl⟩
    obtain ⟨x,_,g⟩ := t.survives _ a
    have d : x ∈ WSA.back (binaryTable q) v.reverse {y} := by
      rw [back,← e]
      exact ⟨i,hi,g⟩
    obtain ⟨z,hz,b⟩ := d
    have eq : z = y := hz
    subst z
    exact ⟨y,⟨x,g,b⟩,py⟩

theorem exchange (hk : 18 ≤ k) (h : k ≤ q) :
    ∃ w, List.length w ≤ cost q ∧ Pins (binaryTable q) k w ∧
      Rigid (binaryTable q) w 0 11 ∧ Rigid (binaryTable q) w 11 0 := by
  let f : Bool → ℕ := fun b => if b then 11 else 0
  let g : Bool → ℕ := fun b => if b then 0 else 11
  have u : Function.Injective f := by intro a b; cases a <;> cases b <;> simp [f]
  have v : Function.Injective g := by intro a b; cases a <;> cases b <;> simp [g]
  obtain ⟨w,l,p,r⟩ := sparse (by omega : 11 ≤ k) h (ι := Bool) (by simp; omega)
    (u := f) (v := g) (fun b => by unfold f; split <;> omega)
    (fun b => by unfold g; split <;> omega) u v
  exact ⟨w,l,p,r false,r true⟩

theorem output (a : Finish (binaryTable q) k i ↑S u)
    (p : Pins (binaryTable q) k w) (g : Rigid (binaryTable q) w i j) :
    Finish (binaryTable q) k j ↑S (u++w) := by
  refine ⟨a.pins.cat p,?_⟩
  intro x hx y
  rw [path_append]
  constructor
  · rintro ⟨z,r,b⟩
    obtain ⟨d,rfl⟩ := (a.row x hx z).mp r
    exact ⟨d,g.out.unique b⟩
  · rintro ⟨d,rfl⟩
    exact ⟨i,(a.row x hx i).mpr ⟨d,rfl⟩,g.path⟩

theorem close (hk : 14 ≤ k) (h : k ≤ q) (g : Good k S) (c : S.card = 6)
    (l : w.length ≤ cost q) (p : Pins (binaryTable q) k w) (r : Rigid (binaryTable q) w 0 11) :
    ∃ z, List.length z ≤ (4*k)*cost q ∧ Finish (binaryTable q) k 11 ↑S z := by
  obtain ⟨d,_,b⟩ := last_shape hk
  obtain ⟨u,lu,pu,t⟩ := Travel.same (by omega : 11 ≤ k) h g.toBlock d.toBlock (c.trans b.symm)
  obtain ⟨v,lv,_,f⟩ := recovery hk h
  refine ⟨_,?_,output (Finish.cat pu t f) p r⟩
  have e := (erase hk h).1
  have a := (collection (by omega : 6 ≤ k) h).1
  have x := cell_cost (by omega : 6 ≤ q)
  have z := Nat.mul_le_mul_right (cost q) (show 8+2*k+(k-2) ≤ 4*k by omega)
  rw [Nat.add_mul,Nat.add_mul] at z
  have m := Nat.mul_le_mul_left (k-2) x
  simp only [List.length_append,e,a]
  omega

end Journey

end
end WSA
