import WSA.Machine

/-! A group of permutations on the data sites, implemented by tight words. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

def front : Set ℕ := {0,2,4}
def DataSite (q i : ℕ) := 6 ≤ i ∧ i < q

structure Mobile (q : ℕ) (f : Equiv.Perm ℕ) : Prop where
  fixed : ∀ i, ¬ DataSite q i → f i = i
  word : ∃ w, Tight (binaryTable q) w front front ∧
    ∀ x ≥ 6, Rigid (binaryTable q) w x (f x)

variable {q k i a b c x y z : ℕ} {f g : Equiv.Perm ℕ}

theorem Mobile.mem (h : Mobile q f) (x : ℕ) : DataSite q (f x) ↔ DataSite q x := by
  constructor
  · intro p
    by_contra e
    rw [h.fixed _ e] at p
    contradiction
  · intro p
    by_contra e
    have r := f.injective (h.fixed _ e)
    rw [r] at e
    contradiction

theorem Mobile.ge (h : Mobile q f) (m : 6 ≤ x) : 6 ≤ f x := by
  by_cases p : DataSite q x
  · exact ((h.mem _).mpr p).1
  · rwa [h.fixed _ p]

theorem Mobile.lt (h : Mobile q f) (m : x < q) : f x < q := by
  by_cases p : DataSite q x
  · exact ((h.mem _).mpr p).2
  · rwa [h.fixed _ p]

theorem Mobile.one (q : ℕ) : Mobile q 1 :=
  ⟨fun _ _ => rfl,[],Tight.nil _ _,fun _ _ => Rigid.nil _⟩

theorem Mobile.mul (a : Mobile q f) (b : Mobile q g) : Mobile q (f*g) := by
  obtain ⟨u,h,i⟩ := a.word
  obtain ⟨v,l,j⟩ := b.word
  exact ⟨fun x e => by rw [Perm.mul_apply,b.fixed x e,a.fixed x e],
    v++u,l.cat h,fun x m => (j x m).cat (i _ (b.ge m))⟩

theorem Mobile.pow (a : Mobile q f) (n : ℕ) : Mobile q (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one _
  | succ n ih => rw [pow_succ]; exact ih.mul a

theorem Mobile.inv (h : Mobile q f) : Mobile q f⁻¹ := by
  let code (n : ℕ) (i : Fin q) : Fin q := ⟨(f^n) i.val,(h.pow n).lt i.isLt⟩
  obtain ⟨xs,len,mem⟩ := cover (Q := Fin q → Fin q)
  obtain ⟨a,b,lt,_,eq⟩ := collision xs len.le code (fun _ _ => mem _)
  have e : f^a = f^b := by
    ext x
    by_cases v : x < q
    · exact congrArg Fin.val (congrFun eq ⟨x,v⟩)
    · have r : ¬ DataSite q x := fun t => v t.2
      rw [(h.pow _).fixed x r,(h.pow _).fixed x r]
  have r : f^(b-a) = 1 := by
    apply mul_left_cancel (a := f^a)
    rw [← pow_add,Nat.add_sub_of_le lt.le,mul_one,e]
  have s : f^(b-a-1) = f⁻¹ := by
    apply mul_right_cancel (b := f)
    rw [← pow_succ,inv_mul_cancel,show b-a-1+1=b-a by omega,r]
  rw [← s]
  exact h.pow _

theorem Mobile.conj (m : Mobile q f) (n : Mobile q (cycle3 a b c)) :
    Mobile q (cycle3 (f a) (f b) (f c)) := by
  have t := (m.mul n).mul m.inv
  rw [cycle3,← mul_assoc,mul_swap_eq_swap_mul f a b,mul_assoc _ f,
    mul_swap_eq_swap_mul f b,mul_assoc,mul_assoc,mul_inv_cancel,mul_one] at t
  exact t

theorem Mobile.pins (h : Mobile q f) :
    ∃ w, Pins (binaryTable q) (max q 6) w ∧ Tight (binaryTable q) w front front ∧
      ∀ x ≥ 6, Rigid (binaryTable q) w x (f x) := by
  obtain ⟨w,t,r⟩ := h.word
  refine ⟨w,?_,t,r⟩
  intro i hi
  have e := r i (by omega)
  rwa [h.fixed i (by unfold DataSite; omega)] at e

theorem mobile_triple (h : 11 ≤ q) : Mobile q triple := by
  refine ⟨fun i e => ?_,ones 4,?_,fun i hi => perm_after_cell (ones_four q) (by omega)⟩
  · unfold DataSite at e
    rw [triple_formula]
    split_ifs <;> omega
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
    by_cases l : i < 6
    · refine ⟨if i=5 then 3 else i,?_,?_⟩
      · simp only [front,Set.mem_insert_iff,Set.mem_singleton_iff] at *
        split_ifs <;> first | omega | simp_all
      rw [ones_four]
      refine ⟨if i=5 then 3 else i,?_,?_⟩
      · simp only [front,Set.mem_insert_iff,Set.mem_singleton_iff,cell] at *
        split_ifs <;> omega
      · rw [graph,triple_formula]
        split_ifs <;> omega
    · refine ⟨triple i,?_,(perm_after_cell (ones_four q) (x := i) (by omega)).path⟩
      simp only [front,Set.mem_insert_iff,Set.mem_singleton_iff,triple_formula]
      split_ifs <;> first | omega | simp_all

end
end WSA
