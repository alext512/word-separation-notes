import WSA.Journey.Recovery
import WSA.Journey.Order

/-! A simultaneous traversal with an explicit bounded word between each pair of consecutive cuts. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Journey

open Transport

variable {N : Tab ℕ} {S : Set ℕ} {k q m : ℕ} {B : Word}

def Gaps (N : Tab ℕ) (k q : ℕ) (X : Fin m → Set ℕ) (C : Cuts B m) : Prop :=
  ∀ i j, i.val+1 = j.val → ∃ w, List.length w ≤ 3*cost q ∧ Pins N k w ∧
    Tight N w (X i) (X j) ∧ C.pre j = C.pre i ++ w ∧ C.post i = w ++ C.post j

structure Tour (N : Tab ℕ) (k q : ℕ) (S : Set ℕ) (X : Fin m → Set ℕ) (C : Cuts B m) : Prop where
  length : B.length ≤ (m*3+4*k)*cost q
  close : Finish N k 11 S B
  order : OrderedCuts C
  cuts : ∀ i, Pins N k (C.pre i) ∧ Tight N (C.pre i) S (X i) ∧ Finish N k 11 (X i) (C.post i)
  entry : ∀ i, i.val = 0 → (C.pre i).length ≤ 3*cost q
  gaps : Gaps N k q X C

theorem tour (X : Fin m → Set ℕ)
    (start : ∀ i, i.val = 0 → Travel N k q 3 S (X i))
    (step : ∀ i j, i.val+1 = j.val → Travel N k q 3 (X i) (X j))
    (last : m = 0 → ∃ w, List.length w ≤ (4*k)*cost q ∧ Finish N k 11 S w)
    (exit : ∀ i, i.val+1 = m → ∃ w, List.length w ≤ (4*k)*cost q ∧ Finish N k 11 (X i) w) :
    ∃ (B : Word) (C : Cuts B m), Tour N k q S X C := by
  induction m generalizing S with
  | zero =>
    obtain ⟨w,l,f⟩ := last rfl
    let C : Cuts w 0 := ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i⟩
    exact ⟨w,C,by simpa using l,f,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨u,lu,pu,t⟩ := start 0 rfl
    obtain ⟨B,C,r⟩ := ih (S := X 0) (fun i => X i.succ)
      (fun i e => step 0 i.succ (by simp [e]))
      (fun i j e => step i.succ j.succ (by simp [e]))
      (fun h => exit 0 (by simp [h])) (fun i e => exit i.succ (by simp [e]))
    refine ⟨_,C.push u,?_,Finish.cat pu t r.close,r.order.push _,?_,?_,?_⟩
    · have l := r.length
      rw [List.length_append,Nat.succ_mul,show m*3+3+4*k=3+(m*3+4*k) by omega,Nat.add_mul]
      exact Nat.add_le_add lu l
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨pu,t,r.close⟩
      | succ i =>
        obtain ⟨b,e,g⟩ := r.cuts i
        exact ⟨pu.cat b,t.cat e,g⟩
    · intro i hi
      have e : i = 0 := Fin.ext hi
      subst i
      exact lu
    · intro i j e
      cases j using Fin.cases with
      | zero => simp at e
      | succ j =>
        cases i using Fin.cases with
        | zero =>
          obtain ⟨p,h,_⟩ := r.cuts j
          have a : j.val = 0 := by simp at e; omega
          exact ⟨C.pre j,r.entry j a,p,h,rfl,(C.split j).symm⟩
        | succ i =>
          obtain ⟨w,l,p,h,a,b⟩ := r.gaps i j (by simpa using e)
          exact ⟨w,l,p,h,by simp [Cuts.push,a,List.append_assoc],b⟩

theorem Gaps.prepend {X : Fin m → Set ℕ} {C : Cuts B m}
    (h : Gaps N k q X C) (u : Word) : Gaps N k q X (C.prepend u) := by
  intro i j e
  obtain ⟨w,l,p,t,a,b⟩ := h i j e
  exact ⟨w,l,p,t,by simp [Cuts.prepend,a,List.append_assoc],b⟩

end Journey

end
end WSA
