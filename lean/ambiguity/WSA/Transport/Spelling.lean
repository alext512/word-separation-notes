import WSA.Window
import Mathlib.Data.Nat.ModEq

/-! Short realizations of permutations of the outside sites, in both orientations. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Transport

structure Spells (q n : ℕ) (f : Equiv.Perm ℕ) : Prop where
  fixed : ∀ i, ¬ DataSite q i → f i = i
  word : ∃ w, List.length w ≤ n ∧ Tight (binaryTable q) w front front ∧
    ∀ x ≥ 6, Rigid (binaryTable q) w x (f x)

structure Short (q n : ℕ) (f : Equiv.Perm ℕ) : Prop where
  fwd : Spells q n f
  bwd : Spells q n f⁻¹

variable {q k n m i a b c x y z : ℕ} {f g : Equiv.Perm ℕ}

theorem Spells.mobile (r : Spells q n f) : Mobile q f := by
  obtain ⟨w,_,h,t⟩ := r.word
  exact ⟨r.fixed,w,h,t⟩

theorem Spells.weaken (r : Spells q n f) (l : n ≤ m) : Spells q m f := by
  obtain ⟨w,e,h,t⟩ := r.word
  exact ⟨r.fixed,w,e.trans l,h,t⟩

theorem Spells.one (q n : ℕ) : Spells q n 1 :=
  ⟨fun _ _ => rfl,[],Nat.zero_le _,Tight.nil _ _,fun _ _ => Rigid.nil _⟩

theorem Spells.mul (a : Spells q n f) (b : Spells q m g) : Spells q (n+m) (f*g) := by
  obtain ⟨u,d,h,i⟩ := a.word
  obtain ⟨v,e,l,j⟩ := b.word
  exact ⟨(a.mobile.mul b.mobile).fixed,
    v++u,by rw [List.length_append]; omega,l.cat h,fun x p => (j x p).cat (i _ (b.mobile.ge p))⟩

theorem Spells.pow (a : Spells q n f) (r : ℕ) : Spells q (r*n) (f^r) := by
  induction r with
  | zero => rw [pow_zero]; exact .one _ _
  | succ r ih => rw [pow_succ,Nat.succ_mul]; exact ih.mul a

theorem Spells.period (r : Spells q n f) (p : f^(k+1)=1) (l : n ≤ m) (t : k*n ≤ m) :
    Short q m f := by
  have e : f^k = f⁻¹ := by
    apply mul_right_cancel (b := f)
    rw [← pow_succ,p,inv_mul_cancel]
  exact ⟨r.weaken l, e ▸ (r.pow k).weaken t⟩

theorem Short.weaken (r : Short q n f) (l : n ≤ m) : Short q m f :=
  ⟨r.fwd.weaken l,r.bwd.weaken l⟩

theorem Short.one (q n : ℕ) : Short q n 1 :=
  ⟨.one q n, by rw [inv_one]; exact .one q n⟩

theorem Short.mul (a : Short q n f) (b : Short q m g) : Short q (n+m) (f*g) :=
  ⟨a.fwd.mul b.fwd, by rw [mul_inv_rev,add_comm]; exact b.bwd.mul a.bwd⟩

theorem Short.inv (a : Short q n f) : Short q n f⁻¹ :=
  ⟨a.bwd, by rw [inv_inv]; exact a.fwd⟩

theorem Short.conj (r : Short q n f) (t : Short q m (cycle3 a b c)) :
    Short q (m+2*n) (cycle3 (f a) (f b) (f c)) := by
  have e := (r.mul t).mul r.inv
  rw [cycle3,← mul_assoc,mul_swap_eq_swap_mul f a b,mul_assoc _ f,
    mul_swap_eq_swap_mul f b,mul_assoc,mul_assoc,mul_inv_cancel,mul_one,
    show n + m + n = m + 2*n by omega] at e
  exact e

theorem shorten_triple (h : 11 ≤ q) : Short q 8 triple := by
  have per : triple^(2+1) = 1 := by
    rw [← scatter_four, ← pow_mul, show 4*(2+1)=6*2 by decide,
      pow_mul, scatter_six, one_pow]
  apply Spells.period (n := 4) _ per (by decide) (by decide)
  refine ⟨(mobile_triple h).fixed,ones 4,le_rfl,?_,fun i hi =>
    perm_after_cell (ones_four q) (by omega)⟩
  apply Tight.of_survival
  · ext y
    unfold after image
    rw [ones_four]
    change (∃ i ∈ front, ∃ t, cell 2 i t ∧ triple t = y) ↔ y ∈ front
    constructor
    · rintro ⟨i,m,t,e,rfl⟩
      simp only [front,Set.mem_insert_iff,Set.mem_singleton_iff,cell,triple_formula] at *
      split_ifs <;> omega
    · intro m
      refine ⟨if y=2 then 4 else y,?_,y,?_,?_⟩ <;>
        simp only [front,Set.mem_insert_iff,Set.mem_singleton_iff,cell,triple_formula] at * <;>
        split_ifs <;> omega
  · intro i hi
    have ne : i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 4 := by simpa [front] using hi
    let j := if i=5 then 3 else i
    refine ⟨triple j,?_,?_⟩
    · simp only [front, Set.mem_insert_iff, Set.mem_singleton_iff, triple_formula, j]
      split_ifs <;> first | omega | simp_all
    rw [ones_four]
    exact ⟨j,by unfold cell j; split_ifs <;> omega,rfl⟩

end Transport

end
end WSA
