/- Source ranges and CC0 attribution are in INPUTS.md. -/
import WSA.Public.Core
import Mathlib.Computability.NFA

/-! The two numbered machine predicates agree with ordinary Mathlib acceptance
on arbitrary finite state types. The nondeterministic start set is a singleton. -/
namespace WordSeparation.Models
open ReversalCore
universe u

variable {E : Type u} {q n : ℕ} {u v : Word}

def DLimit (n : ℕ) (u v : Word) : Prop :=
  ∃ (E : Type u) (f : Fintype E), @Fintype.card E f ≤ n ∧
    ∃ M : _root_.DFA Bool E, u ∈ M.accepts ∧ v ∉ M.accepts

def NLimit (n : ℕ) (u v : Word) : Prop :=
  ∃ (E : Type u) (f : Fintype E), @Fintype.card E f ≤ n ∧
    ∃ (M : _root_.NFA Bool E) (x : E), M.start = {x} ∧ u ∈ M.accepts ∧ v ∉ M.accepts

theorem d_same (A : ReversalCore.DFA (Fin q)) (M : _root_.DFA Bool E) (e : Fin q ≃ E)
    (s : e A.start = M.start) (f : ∀ i, A.final i ↔ e i ∈ M.accept)
    (t : ∀ b i, e (A.table b i) = M.step (e i) b) (w : Word) :
    A.accepts w ↔ w ∈ M.accepts := by
  have r (i : Fin q) (y : Word) : e (run A.table y i) = M.evalFrom (e i) y := by
    induction y generalizing i with
    | nil => rfl
    | cons b y ih => rw [run_cons,ih,t]; rfl
  change A.final _ ↔ M.evalFrom M.start w ∈ M.accept
  rw [f,r,s]

theorem n_same (A : ReversalCore.NFA (Fin q)) (M : _root_.NFA Bool E) (e : Fin q ≃ E)
    (s : M.start = {e A.start}) (f : ∀ i, A.final i ↔ e i ∈ M.accept)
    (t : ∀ b i j, A.table b i j ↔ e j ∈ M.step (e i) b) (w : Word) :
    A.accepts w ↔ w ∈ M.accepts := by
  have reach (P : Set E) (v : Word) (j : Fin q) :
      e j ∈ M.evalFrom P v ↔ ∃ i : Fin q, e i ∈ P ∧ Path A.table v i j := by
    induction v generalizing P with
    | nil => simp [Path]
    | cons b v ih =>
      change e j ∈ M.evalFrom (M.stepSet P b) v ↔ _
      rw [ih]
      constructor
      · rintro ⟨i,m,h⟩
        obtain ⟨x,p,r⟩ := (M.mem_stepSet _ _ _).mp m
        obtain ⟨k,rfl⟩ := e.surjective x
        exact ⟨k,p,i,(t _ _ _).mpr r,h⟩
      · rintro ⟨k,p,i,r,h⟩
        exact ⟨i,(M.mem_stepSet _ _ _).mpr ⟨_,p,(t _ _ _).mp r⟩,h⟩
  rw [_root_.NFA.mem_accepts,s]
  constructor
  · rintro ⟨j,h,p⟩
    exact ⟨e j,(f j).mp h,(reach _ w j).mpr ⟨A.start,rfl,p⟩⟩
  · rintro ⟨x,h,p⟩
    obtain ⟨j,rfl⟩ := e.surjective x
    obtain ⟨i,z,r⟩ := (reach _ w j).mp p
    have eq := e.injective (Set.mem_singleton_iff.mp z)
    exact ⟨j,(f j).mpr h,eq ▸ r⟩

theorem d_equiv : DAtMost n u v ↔ DLimit.{u} n u v := by
  constructor
  · rintro ⟨q,h,A,a,b⟩
    let e := (Equiv.ulift.{u,0} (α:=Fin q)).symm
    let M : _root_.DFA Bool (ULift.{u} (Fin q)) :=
      ⟨fun i x => e (A.table x (e.symm i)),e A.start,fun i => A.final (e.symm i)⟩
    have same := d_same A M e rfl (fun _ => Iff.rfl) (fun _ _ => rfl)
    exact ⟨_,inferInstance,by simpa using h,M,(same u).mp a,fun p => b ((same v).mpr p)⟩
  · rintro ⟨E,fin,h,M,a,b⟩
    let e := (Fintype.equivFin E).symm
    let A : ReversalCore.DFA (Fin (Fintype.card E)) :=
      ⟨e.symm M.start,fun i => e i ∈ M.accept,fun c i => e.symm (M.step (e i) c)⟩
    have same := d_same A M e (e.apply_symm_apply _) (fun _ => Iff.rfl)
      (fun _ _ => e.apply_symm_apply _)
    exact ⟨_,h,A,(same u).mpr a,fun p => b ((same v).mp p)⟩

theorem n_equiv : NAtMost n u v ↔ NLimit.{u} n u v := by
  constructor
  · rintro ⟨q,h,A,a,b⟩
    let e := (Equiv.ulift.{u,0} (α:=Fin q)).symm
    let M : _root_.NFA Bool (ULift.{u} (Fin q)) :=
      ⟨fun i x j => A.table x (e.symm i) (e.symm j),{e A.start},fun i => A.final (e.symm i)⟩
    have same := n_same A M e rfl (fun _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
    exact ⟨_,inferInstance,by simpa using h,M,_,rfl,(same u).mp a,fun p => b ((same v).mpr p)⟩
  · rintro ⟨E,fin,h,M,x,s,a,b⟩
    let e := (Fintype.equivFin E).symm
    let A : ReversalCore.NFA (Fin (Fintype.card E)) :=
      ⟨e.symm x,fun i => e i ∈ M.accept,fun c i j => e j ∈ M.step (e i) c⟩
    have same := n_same A M e (by change M.start = {e (e.symm x)}; rw [e.apply_symm_apply,s])
      (fun _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
    exact ⟨_,h,A,(same u).mpr a,fun p => b ((same v).mp p)⟩

end WordSeparation.Models
