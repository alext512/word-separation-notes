import WSA.Eraser
import Mathlib.GroupTheory.Perm.Basic

/-!
Rotation of the first q natural-number sites. Sites from q on are
isolated fixed points used only to simplify indexing. The actual
separator will be restricted to Fin q.
-/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {N : Tab ℕ} {a b q k n x y : ℕ} {w : Word}

def spin (q n x : ℕ) :=
  if q ≤ x then x else if q ≤ x+n then x+n-q else x+n

@[simp] theorem spin_zero (q x : ℕ) : spin q 0 x = x := by
  unfold spin
  split_ifs <;> omega

@[simp] theorem spin_full (q x : ℕ) : spin q q x = x := by
  unfold spin
  split_ifs <;> omega

theorem spin_add (le : a+b ≤ q) (x : ℕ) :
    spin q b (spin q a x) = spin q (a+b) x := by
  unfold spin
  split_ifs <;> omega

theorem spin_up (h : x + n < q) : spin q n x = x+n := by
  unfold spin
  split_ifs <;> omega

theorem spin_down (h : x < q) (e : n ≤ x) : spin q (q-n) x = x-n := by
  unfold spin
  split_ifs <;> omega

theorem spin_large (e : q ≤ x) (n : ℕ) : spin q n x = x := if_pos e

theorem spin_lt (a : n ≤ q) (b : x < q) : spin q n x < q := by
  unfold spin
  split_ifs <;> omega

def rotor (le : n ≤ q) : Equiv.Perm ℕ where
  toFun := spin q n
  invFun := spin q (q-n)
  left_inv := fun i => by rw [spin_add (by omega),Nat.add_sub_of_le le,spin_full]
  right_inv := fun i => by rw [spin_add (by omega),Nat.sub_add_cancel le,spin_full]

@[simp] theorem rotor_apply (le : n ≤ q) (x : ℕ) : rotor le x = spin q n x := rfl
@[simp] theorem rotor_symm (le : n ≤ q) (x : ℕ) :
    (rotor le).symm x = spin q (q-n) x := rfl

def graph (f : ℕ → ℕ) : Rel ℕ := fun x y => f x = y

theorem rigid_graph (f : Equiv.Perm ℕ) (g : Path N w = graph f) (x : ℕ) :
    Rigid N w x (f x) := by
  constructor
  · rw [single_iff,g]
    intro i
    exact eq_comm
  · rw [g]
    exact fun _ e => f.injective e

def HasRotor (N : Tab ℕ) (q : ℕ) : Prop := 0 < q ∧ N false = graph (spin q 1)

def zeros (n : ℕ) : Word := List.replicate n false
def ones (n : ℕ) : Word := List.replicate n true

theorem HasRotor.path (h : HasRotor N q) (le : n ≤ q) :
    Path N (zeros n) = graph (spin q n) := by
  induction n with
  | zero =>
    funext i j
    simp [zeros,graph]
  | succ n ih =>
    rw [show zeros (n+1) = [false] ++ zeros n by
      simp only [zeros,List.replicate_succ,List.singleton_append]]
    rw [path_append,path_bit,h.2,ih (by omega)]
    funext i j
    simp only [comp,graph,exists_eq_left']
    rw [spin_add (by omega),Nat.add_comm 1]

theorem HasRotor.rigid (h : HasRotor N q) (le : n ≤ q) (x : ℕ) :
    Rigid N (zeros n) x (spin q n x) :=
  rigid_graph (rotor le) (h.path le) x

theorem HasRotor.multiple (h : HasRotor N q) {n : ℕ} (dv : q ∣ n) (x : ℕ) :
    Single N (zeros n) x x := by
  obtain ⟨r,rfl⟩ := dv
  induction r with
  | zero => simp only [Nat.mul_zero]; exact Single.nil _
  | succ r ih =>
    rw [Nat.mul_succ,show zeros (q*r+q)=zeros (q*r) ++ zeros q from List.replicate_add _ _ _]
    exact ih.cat (by simpa only [spin_full] using (h.rigid le_rfl x).out)

theorem HasRotor.pins (h : HasRotor N q) : Pins N q [false] := by
  intro i hi
  have t := h.rigid h.1 i
  rw [spin_large hi] at t
  exact t

theorem HasRotor.first (h : HasRotor N q) (c : ClosedAt N q) :
    Rotates (WSA.first N q) := by
  let f : Fin q → Fin q := fun i => ⟨spin q 1 i.val,spin_lt h.1 i.isLt⟩
  have inj : Function.Injective f := by
    intro i j e
    exact Fin.ext ((rotor h.1).injective (congrArg Fin.val e))
  let p := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩)
  exact ⟨p,fun i => Single.first c (i := i) (j := f i) (h.rigid h.1 i.val).out⟩

theorem conjugated_path (h : HasRotor N q) (le : n ≤ q) (w : Word) (i j : ℕ) :
    Path N (zeros n ++ w ++ zeros (q-n)) i j ↔
      Path N w (spin q n i) (spin q n j) := by
  have l := h.rigid le i
  have r : Rigid N (zeros (q-n)) (spin q n j) j := by
    simpa only [spin_add (q := q) (a := n) (b := q-n) (by omega),Nat.add_sub_of_le le,spin_full] using
      h.rigid (Nat.sub_le q n) (spin q n j)
  rw [path_append,path_append]
  constructor
  · rintro ⟨b,⟨a,g,f⟩,e⟩
    rwa [l.out.unique g,r.into _ e] at f
  · intro p
    exact ⟨_,⟨_,l.path,p⟩,r.path⟩

end
end WSA
