import WSA.Paths
import Mathlib.Tactic.Ring

/-! Uniform walks, shared cycles and deletion at equally spaced boundaries. -/
namespace WSA
open ReversalCore
open scoped Classical
noncomputable section

variable {Q : Type} {R X Y : Rel Q} {a b c : Q} {i j k p n : ℕ}

theorem rp_join (h : rp R i a b) (g : rp R j b c) : rp R (i+j) a c := by
  rw [rp_add]
  exact ⟨b,h,g⟩

theorem rp_split (h : rp R k a b) (e : i+j=k) :
    ∃ c, rp R i a c ∧ rp R j c b := by
  rw [← e,rp_add] at h
  exact h

theorem rp_mono (h : X ≤ Y) (n : ℕ) : rp X n ≤ rp Y n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact comp_mono h ih

theorem rp_mul (R : Rel Q) (m n : ℕ) : rp R (m*n) = rp (rp R m) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,rp_add,ih,rp_succ']

theorem rp_repeat (h : rp R p a a) (d : p ∣ k) : rp R k a a := by
  obtain ⟨m,rfl⟩ := d
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ]; exact rp_join ih h

def opp (R : Rel Q) : Rel Q := fun i j => R j i

@[simp] theorem opp_opp (R : Rel Q) : opp (opp R) = R := rfl
@[simp] theorem opp_eq : opp (@Eq Q) = Eq := by
  funext x y
  exact propext eq_comm

theorem opp_comp (R S : Rel Q) : opp (R ⨾ S) = opp S ⨾ opp R := by
  funext i j
  exact propext (exists_congr fun _ => and_comm)

theorem opp_rp (R : Rel Q) (k : ℕ) : opp (rp R k) = rp (opp R) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [rp_succ,opp_comp,ih,rp_succ']

theorem rp_opp_iff : rp (opp R) n a b ↔ rp R n b a := by
  rw [← opp_rp]
  rfl

theorem opp_le {S : Rel Q} : opp R ≤ opp S ↔ R ≤ S :=
  ⟨fun h i j => h j i,fun h i j => h j i⟩

/-- All segments of a witness, including prefixes and suffixes. -/
theorem rp_sequence (h : rp R n a b) : ∃ f : ℕ → Q,
    f 0 = a ∧ f n = b ∧ ∀ i j, i+j ≤ n → rp R j (f i) (f (i+j)) := by
  induction n generalizing a with
  | zero =>
    change a = b at h
    refine ⟨fun _ => a,rfl,h,?_⟩
    intro i j le
    rw [show j=0 by omega]
    rfl
  | succ n ih =>
    obtain ⟨x,e,t⟩ := h
    obtain ⟨f,hs,he,seg⟩ := ih t
    let g : ℕ → Q := fun k => Nat.casesOn k a f
    refine ⟨g,rfl,he,?_⟩
    rintro (_|i) (_|j) le
    · rfl
    · rw [Nat.zero_add]
      exact ⟨x,e,by simpa only [Nat.zero_add,hs] using seg 0 j (by omega)⟩
    · rfl
    · rw [Nat.succ_add]
      exact seg i (j+1) (by omega)

/-- On edges lying on a closed walk, the first relation implies the second. -/
def OnCycle (X Y : Rel Q) : Prop :=
  ∀ i j, X i j → (∃ k, rp X k j i) → Y i j

theorem OnCycle.opp (h : OnCycle X Y) : OnCycle (WSA.opp X) (WSA.opp Y) := by
  rintro i j edge ⟨k,ret⟩
  exact h j i edge ⟨k,rp_opp_iff.mp ret⟩

theorem OnCycle.common (h : OnCycle X Y) (walk : rp X n a b) (back : rp X k b a) :
    rp (X ⊓ Y) n a b := by
  induction n generalizing a k with
  | zero => exact walk
  | succ n ih =>
    obtain ⟨x,e,t⟩ := walk
    have common : (X ⊓ Y) a x := ⟨e,h a x e ⟨_,rp_join t back⟩⟩
    have r : rp X (k+1) b x := by rw [rp_succ']; exact ⟨a,back,e⟩
    exact ⟨x,common,ih t r⟩

variable [Fintype Q] {q d : ℕ}

theorem cover : ∃ xs : List Q, xs.length = Fintype.card Q ∧ ∀ x : Q, x ∈ xs :=
  ⟨Finset.univ.toList,by simp,by simp⟩

theorem asCover (Q : Type) [Fintype Q] :
    ∃ C : Cover Q, C.size = Fintype.card Q := by
  obtain ⟨xs,h,k⟩ := cover (Q := Q)
  exact ⟨⟨xs,k⟩,h⟩

/-- Sample q+1 boundaries d steps apart. The intervening loop has length
at least d and divisible by d, a useful stronger variant of a residue test. -/
theorem spaced_loop (size : Fintype.card Q ≤ q) (walk : rp R n a b) (room : q*d ≤ n) :
    ∃ (x : Q) (l t r : ℕ), l+t+r=n ∧ d ≤ t ∧ d ∣ t ∧
      rp R l a x ∧ rp R t x x ∧ rp R r x b := by
  obtain ⟨f,hs,he,seg⟩ := rp_sequence walk
  obtain ⟨xs,len,mem⟩ := cover (Q := Q)
  obtain ⟨i,j,lt,le,eq⟩ := collision xs (len.le.trans size) (fun i => f (i*d))
    (fun _ _ => mem _)
  have hj : j*d ≤ n := (Nat.mul_le_mul_right d le).trans room
  have split : i*d + (j-i)*d = j*d := by rw [← Nat.add_mul,Nat.add_sub_of_le lt.le]
  have low : d ≤ (j-i)*d := Nat.le_mul_of_pos_left d (by omega)
  refine ⟨f (i*d),i*d,(j-i)*d,n-j*d,by omega,low,dvd_mul_left _ _,?_,?_,?_⟩
  · simpa only [hs,Nat.zero_add] using seg 0 (i*d) (by omega)
  · simpa only [split,← eq] using seg (i*d) ((j-i)*d) (by omega)
  · simpa only [Nat.add_sub_of_le hj,he,eq] using seg (j*d) (n-j*d) (by omega)

/-- A q-step walk visits a vertex with a common return of length 1 through q. -/
theorem hit_cycle (size : Fintype.card Q ≤ q) (h : OnCycle X Y) (walk : rp X q a b) :
    ∃ (z : Q) (i p : ℕ), i ≤ q ∧ 0 < p ∧ p ≤ q ∧
      rp X i a z ∧ rp X (q-i) z b ∧ rp (X ⊓ Y) p z z := by
  obtain ⟨z,i,p,r,len,lo,_,l,t,k⟩ := spaced_loop size walk (d := 1) (by simp)
  refine ⟨z,i,p,by omega,lo,by omega,l,?_,h.common t t⟩
  rw [show q-i=p+r by omega]
  exact rp_join t k

theorem shorten (size : Fintype.card Q ≤ q) (walk : rp R n a b) (room : q*d ≤ n) :
    ∃ t, d ≤ t ∧ d ∣ t ∧ t ≤ n ∧ rp R (n-t) a b := by
  obtain ⟨z,i,t,r,len,lo,dv,h,_,k⟩ := spaced_loop size walk room
  refine ⟨t,lo,dv,by omega,?_⟩
  rw [show n-t=i+r by omega]
  exact rp_join h k

end
end WSA
