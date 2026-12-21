import WSA.Action
import WSA.Gaps

/-! Stabilizing one row when a site survives each gap. Only the bound of three sites is used. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace FiveCuts

variable {Q : Type} {T : Tab Q} {x y : Q} {u v w e g : Word} {H L : List Word}

def Stays (T : Tab Q) (x : Q) (H : List Word) := ∀ g ∈ H, Path T g x x

def Fixed (T : Tab Q) (x : Q) (H : List Word) (e : Word) :=
  ∀ g ∈ H, after T (g++e) (endsAt T e x) = endsAt T e x

def turn (H : List Word) := line [] H
def twice (H : List Word) := line (turn H) H

theorem Stays.sub (h : Stays T x H) (l : L ⊆ H) : Stays T x L :=
  fun _ m => h _ (l m)

theorem Stays.line (h : Stays T x H) (r : Path T e x x) : Path T (WSA.line e H) x x := by
  induction H with
  | nil => exact r
  | cons g H ih =>
    rw [WSA.line]
    exact path_join (path_join r (h g (by simp))) (ih (h.sub (by simp)))

theorem Stays.turn (h : Stays T x H) : Path T (FiveCuts.turn H) x x := h.line rfl

theorem Stays.twice (h : Stays T x H) : Path T (FiveCuts.twice H) x x := h.line h.turn

theorem Fixed.run (f : Fixed T x H e) (l : L ⊆ H) {P : Set Q}
    (a : after T e P = endsAt T e x) : after T (line e L) P = endsAt T e x := by
  induction L generalizing P with
  | nil => exact a
  | cons g L ih =>
    rw [line,after_append,after_append,a]
    apply ih (List.cons_subset.mp l).2
    rw [← after_append]
    exact f g ((List.cons_subset.mp l).1)

theorem Fixed.eq (f : Fixed T x H e) (l : L ⊆ H) :
    endsAt T (line e L) x = endsAt T e x := by
  simpa only [after_singleton] using f.run l (after_singleton T e x)

theorem Fixed.pass (f : Fixed T x H e) : Fixed T x H (line e H) := by
  intro g a
  rw [f.eq (List.Subset.refl _),after_append]
  apply f.run (List.Subset.refl _)
  rw [← after_append]
  exact f g a

theorem Fixed.small (h : ∀ g ∈ H, Single T g x x) : Fixed T x H [] := by
  intro g a
  have b : endsAt T [] x = {x} := Single.nil _
  rw [b,List.append_nil,after_singleton]
  exact h g a

theorem low (T : Tab Q) (w : Word) {P : Set Q} (m : x ∈ P) :
    endsAt T w x ⊆ after T w P := by
  rw [← after_singleton]
  exact after_mono T w (Set.singleton_subset_iff.mpr m)

theorem reset (h : Stays T x H) (r : Path T e x x)
    (a : after T e Set.univ = endsAt T e x) : Fixed T x H e := by
  intro g l
  let P := after T g (endsAt T e x)
  have m : x ∈ P := ⟨x,r,h _ l⟩
  rw [after_append]
  exact Set.Subset.antisymm ((after_mono T e (Set.subset_univ P)).trans a.subset)
    (low T e m)

variable [Fintype Q]

theorem fourth (size : Fintype.card Q ≤ 3) {a b c d : Q} (ab : a ≠ b) (ac : a ≠ c)
    (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : False := by
  have k := (Finset.card_le_univ ({a,b,c,d} : Finset Q)).trans size
  simp [ab,ac,ad,bc,bd,cd] at k

theorem two_values (size : Fintype.card Q ≤ 3) {A B : Set Q}
    (a : x ∈ A) (b : y ∈ A) (d : x ≠ y) (l : A ⊆ B) : B = A ∨ B = Set.univ := by
  by_cases e : B ⊆ A
  · exact .inl (Set.Subset.antisymm e l)
  obtain ⟨z,m,n⟩ := Set.not_subset.mp e
  right
  apply Set.eq_univ_of_forall
  intro u
  by_contra v
  exact fourth (c := z) (d := u) size d (by rintro rfl; exact n a) (by rintro rfl; exact v (l a))
    (by rintro rfl; exact n b) (by rintro rfl; exact v (l b))
    (by rintro rfl; exact v m)

theorem pair_range (size : Fintype.card Q ≤ 3) (h : Stays T x H)
    (out : g ∈ H) (z : Path T g x y) (d : x ≠ y) {P : Set Q} (m : x ∈ P) :
    after T (turn H) P = endsAt T (turn H) x ∨
    after T (turn H) P = after T (turn H) Set.univ := by
  obtain ⟨L,R,rfl⟩ := List.append_of_mem out
  have a : Path T (turn L) x x := (h.sub (by simp)).turn
  have b := h g (by simp)
  have c := path_join a b
  have v := path_join a z
  let W := turn L ++ g
  have le : endsAt T W x ⊆ after T W P := low T W m
  have u := after_mono T W (Set.subset_univ P)
  unfold turn
  rw [line_append,after_append,ends_append,after_append _ _ _ Set.univ]
  rcases two_values size (A := endsAt T W x) c v d le with e|e
  · left
    exact congrArg (after T (turn R)) e
  · right
    have q : after T W P = after T W Set.univ :=
      Set.Subset.antisymm u (by rw [e]; exact Set.subset_univ _)
    exact congrArg (after T (turn R)) q

end FiveCuts

end
end WSA
