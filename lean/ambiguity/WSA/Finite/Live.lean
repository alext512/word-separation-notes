import WSA.Finite.Unambiguous

/-! A closed family of rows determines every continuation and all longer common prefixes. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Sample.Test

variable {D : Test} {w u : Word}

def Marks (D : Test) (w : Word) :=
  ∀ i : Fin D.n, if bit D.active i.val then D.liftRow (2^i.val) w ∈ D.keep
    else D.liftRow (2^i.val) w = 0

def Hits (D : Test) := ∀ s ∈ D.keep, ∃ i : Fin D.n, s &&& D.active = 2^i.val

theorem image_zero (A : Lines) : image 0 A = 0 := by
  induction A with
  | nil => rfl
  | cons x A ih => simp [image,ih]

theorem lift_zero (D : Test) (w : Word) : D.liftRow 0 w = 0 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [show b::w = [b]++w from rfl,lift_cat,lift_bit,image_zero,ih]

theorem Marks.cat (a : D.Marks w) (g : D.Closed D.keep) (u : Word) : D.Marks (w++u) := by
  intro i
  have t := a i
  rw [lift_cat]
  split <;> rename_i b
  · rw [if_pos b] at t
    exact g.word u t
  · rw [if_neg b] at t
    rw [t,lift_zero]

theorem Hits.one (a : D.Hits) (h : D.Sizes) {i : Fin D.n}
    (m : D.liftRow (2^i.val) w ∈ D.keep) :
    ∃! j : Fin D.n, Path D.table w i j ∧ bit D.active j.val := by
  obtain ⟨j,e⟩ := a _ m
  have t (k : Fin D.n) : Path D.table w i k ∧ bit D.active k.val ↔ j = k := by
    rw [← point h,← bit_and,e,bit_atom,Fin.ext_iff]
  exact ⟨j,(t j).mpr rfl,fun k f => ((t k).mp f).symm⟩

theorem Marks.live (a : D.Marks w) (h : D.Sizes) (g : D.Hits) (i : Fin D.n) :
    RowLive D.table w i ↔ bit D.active i.val := by
  have t := a i
  split at t <;> rename_i b
  · obtain ⟨j,⟨p,_⟩,_⟩ := g.one h t
    exact ⟨fun _ => b,fun _ => ⟨j,p⟩⟩
  · refine iff_of_false ?_ b
    rintro ⟨j,p⟩
    rw [← point h,t] at p
    exact no_bit _ p

theorem Marks.det (a : D.Marks w) (h : D.Sizes) (g : D.Hits) (t : D.Closed D.keep) :
    DetOn D.table w := by
  intro u i m
  have p := a.cat t u i
  rw [if_pos ((a.live h g i).mp m)] at p
  simp only [a.live h g]
  exact g.one h p

theorem Marks.rows (a : D.Marks w) (h : D.Sizes) (g : D.Hits) (t : D.Closed D.keep)
    (e : EU D.table) : Paper.OnRows D.table w := by
  have z := a.det h g t
  refine Paper.rows e (fun v => ?_) (fun _ => z)
  ext i j
  apply Nat.eq_zero_of_not_pos
  intro r
  exact v (z.lasts i ⟨j,(support _ _ _ _).mp r⟩).complete

end Sample.Test

end
end WSA
