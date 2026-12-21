import WSA.Finite.Rank

/-! A synchronized pair certificate for uniqueness on every binary word. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace FiniteTable
open Finset
variable {Q : Type} {T : Tab Q} {R : Rel Q} {i j k l : Q} {w : Word} {b : Bool}

def Apart (T : Tab Q) : Rel Q :=
  fun i j => ∀ w y, Path T w i y → Path T w j y → False

/-- A common transition of a separated pair stays in the relation.
A split of a single state puts the new pair in the relation. -/
def Preserves (R X : Rel Q) :=
  ∀ i j k l, X i k → X j l → ((i = j ∧ k ≠ l) ∨ R i j) → R k l

theorem advance (h : ∀ b, Preserves R (T b)) (e : R i j)
    (u : Path T w i k) (v : Path T w j l) : R k l := by
  induction w generalizing i j with
  | nil => exact (show i = k from u) ▸ (show j = l from v) ▸ e
  | cons a w ih =>
    obtain ⟨p,f,x⟩ := u
    obtain ⟨q,g,y⟩ := v
    exact ih (h a i j p q f g (Or.inr e)) x y

theorem apart_step (e : Apart T i j) (x : T b i k) (y : T b j l) : Apart T k l :=
  fun w z u v => e (b::w) z ⟨k,x,u⟩ ⟨l,y,v⟩

theorem apart_irrefl (T : Tab Q) : Irreflexive (Apart T) :=
  fun i h => h [] i rfl rfl

theorem apart_symm (T : Tab Q) : Symmetric (Apart T) :=
  fun _ _ h w z u v => h w z v u

variable [Fintype Q]

theorem apart_split (h : EU T) (x : T b i k) (y : T b i l) (d : k ≠ l) : Apart T k l := by
  intro w z p q
  have a := (support _ _ _ _).mpr p
  have c := (support _ _ _ _).mpr q
  have t := h (b::w) i z
  rw [val_cons,Matrix.mul_apply] at t
  have e := (sum_le_sum_of_subset_of_nonneg (f := fun s => indic (T b) i s * val T w s z)
    (subset_univ {k,l}) (fun _ _ _ => Nat.zero_le _)).trans t
  rw [sum_insert (by simpa using d),sum_singleton,indic_apply,indic_apply,if_pos x,if_pos y,
    one_mul,one_mul] at e
  omega

theorem apart_preserved (h : EU T) (b : Bool) : Preserves (Apart T) (T b) := by
  rintro i j k l x y (⟨rfl,d⟩|u)
  · exact apart_split h x y d
  · exact apart_step u x y

theorem unique_of_preserves (irr : Irreflexive R) (h : ∀ b, Preserves R (T b)) : EU T := by
  intro w i z
  induction w generalizing i with
  | nil =>
    rw [val_nil,Matrix.one_apply]
    split <;> omega
  | cons b w ih =>
    by_cases p : 0 < val T (b::w) i z
    · obtain ⟨k,a,s⟩ := (support _ _ _ _).mp p
      rw [val_cons,Matrix.mul_apply,sum_eq_single_of_mem k (mem_univ _)]
      · rw [indic_apply,if_pos a,one_mul]
        exact ih k
      · intro l _ d
        by_cases f : T b i l
        · have g : ¬ Path T w l z := fun q =>
            irr z (advance h (h b i i l k f a (Or.inl ⟨rfl,d⟩)) q s)
          rw [Nat.eq_zero_of_not_pos (mt (support _ _ _ _).mp g),mul_zero]
        · rw [indic_apply,if_neg f,zero_mul]
    · omega

theorem unique_iff : EU T ↔
    ∃ R : Rel Q, Irreflexive R ∧ Symmetric R ∧ ∀ b, Preserves R (T b) :=
  ⟨fun h => ⟨Apart T,apart_irrefl T,apart_symm T,apart_preserved h⟩,
    fun ⟨_,i,_,h⟩ => unique_of_preserves i h⟩

theorem within_certificate : Within T ↔
    ∃ (r : Q → Fin (Fintype.card Q)) (R : Rel Q), Irreflexive R ∧ Symmetric R ∧
      ∀ b, Rises r (T b) ∧ Preserves R (level r (T b)) := by
  rw [within_iff]
  constructor
  · rintro ⟨r,m,e⟩
    obtain ⟨R,a,c,d⟩ := unique_iff.mp e
    exact ⟨r,R,a,c,fun b => ⟨m b,d b⟩⟩
  · rintro ⟨r,R,a,_,d⟩
    exact ⟨r,fun b => (d b).1,unique_of_preserves a (fun b => (d b).2)⟩

end FiniteTable

end
end WSA
