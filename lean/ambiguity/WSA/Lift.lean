import WSA.Components
import WSA.Cyclic

/-!
The explicit word constructions for transferring one or two directions.
The direction of the ordered comparison is always accept left, reject right.
-/
namespace WSA
open ReversalCore
open scoped Classical
noncomputable section

variable {Q : Type} {T : Tab Q} {q L n : ℕ} {u v w s t : Word}

/-- Same length and the same count of each letter, even when the words coincide. -/
structure Balanced (u v : Word) : Prop where
  len : u.length = v.length
  counts : ∀ b, u.count b = v.count b

structure PairAt (L : ℕ) (u v : Word) : Prop extends Balanced u v where
  left : u.length = L
  diff : u ≠ v

theorem PairAt.right (h : PairAt L u v) : v.length = L := h.len.symm.trans h.left

@[refl] theorem Balanced.refl (w : Word) : Balanced w w := ⟨rfl,fun _ => rfl⟩
@[symm] theorem Balanced.symm (h : Balanced u v) : Balanced v u :=
  ⟨h.len.symm,fun b => (h.counts b).symm⟩
theorem Balanced.trans (h : Balanced u v) (k : Balanced v w) : Balanced u w :=
  ⟨h.len.trans k.len,fun b => (h.counts b).trans (k.counts b)⟩

theorem Balanced.cat (a : Balanced u v) (b : Balanced s t) :
    Balanced (u ++ s) (v ++ t) :=
  ⟨by simp only [List.length_append,a.len,b.len],fun i => by
    simp only [List.count_append,a.counts,b.counts]⟩

theorem Balanced.repeat (a : Balanced u v) (k : ℕ) :
    Balanced (copies u k) (copies v k) :=
  ⟨by simp only [len_copies,a.len], fun b => by simp only [count_copies,a.counts]⟩

theorem Balanced.frame (a : Balanced u v) (s t : Word) :
    Balanced (s ++ u ++ t) (s ++ v ++ t) :=
  ((Balanced.refl s).cat a).cat (.refl t)

theorem frame_ne (d : u ≠ v) (s t : Word) : s ++ u ++ t ≠ s ++ v ++ t :=
  fun e => d (List.append_cancel_left (List.append_cancel_right e))

def pad (L : ℕ) (w : Word) : Word := w ++ List.replicate (L-w.length) false

theorem Balanced.padAt (a : Balanced u v) (diff : u ≠ v) (le : u.length ≤ L) :
    PairAt L (pad L u) (pad L v) := by
  unfold pad
  rw [← a.len]
  exact ⟨a.cat (.refl _),by rw [List.length_append,List.length_replicate]; omega,
    fun e => diff (List.append_cancel_right e)⟩

theorem PolyLE.pad (a : PolyLE q u v) (b : Balanced u v) (L : ℕ) :
    PolyLE q (WSA.pad L u) (WSA.pad L v) := by
  unfold WSA.pad
  rw [b.len]
  exact a.suffix _

theorem PolyEq.pad (a : PolyEq q u v) (b : Balanced u v) (L : ℕ) :
    PolyEq q (WSA.pad L u) (WSA.pad L v) := ⟨a.1.pad b L,a.2.pad b.symm L⟩

def directed (q : ℕ) (u w : Word) : Word := copies u q ++ w ++ copies u (2*q^2)
def mid (q : ℕ) (u w : Word) : Word := copies u q ++ w ++ copies u q
def block (q : ℕ) (s w t : Word) : Word := copies s (q^2) ++ w ++ copies t (q^2)

def forward (q : ℕ) (u v w : Word) : Word :=
  block q (mid q u u) (mid q u w) (mid q u v)
def backward (q : ℕ) (u v w : Word) : Word :=
  block q (mid q u v) (mid q u w) (mid q u u)

def expand (q : ℕ) := (2*q^2+1)*(2*q+1)

theorem Balanced.directed (a : Balanced u v) (q : ℕ) :
    Balanced (WSA.directed q u u) (WSA.directed q u v) := a.frame _ _

theorem Balanced.forward (a : Balanced u v) (q : ℕ) :
    Balanced (WSA.forward q u v u) (WSA.forward q u v v) := (a.frame _ _).frame _ _

theorem Balanced.backward (a : Balanced u v) (q : ℕ) :
    Balanced (WSA.backward q u v u) (WSA.backward q u v v) := (a.frame _ _).frame _ _

theorem forward_ne (d : u ≠ v) (q : ℕ) : forward q u v u ≠ forward q u v v :=
  frame_ne (frame_ne d _ _) _ _

theorem len_directed (u : Word) (q : ℕ) :
    (directed q u u).length = (2*q^2+q+1)*u.length := by
  simp only [directed,List.length_append,len_copies]
  ring

theorem len_mid (q : ℕ) (a : u.length = v.length) :
    (mid q u v).length = (2*q+1)*u.length := by
  simp only [mid,List.length_append,len_copies,← a]
  ring

theorem len_forward (q : ℕ) (a : u.length = v.length) :
    (forward q u v u).length = expand q * u.length := by
  simp only [forward,block,mid,expand,List.length_append,len_copies,← a]
  ring

theorem len_backward (q : ℕ) (a : u.length = v.length) :
    (backward q u v u).length = expand q * u.length := by
  simp only [backward,block,mid,expand,List.length_append,len_copies,← a]
  ring

theorem LocalLE.cyclic (h : LocalLE T u v) : OnCycle (Path T u) (Path T v) := by
  rintro i j edge ⟨k,ret⟩
  apply h i j _ edge
  exact ⟨copies u k,by rw [path_copies]; exact ret⟩

theorem path_mid (T : Tab Q) (q : ℕ) (u v : Word) :
    Path T (mid q u v) = middle (Path T u) (Path T v) q := by
  simp only [mid,middle,path_append,path_copies,comp_assoc]

theorem path_block (T : Tab Q) (q : ℕ) (s w t : Word) :
    Path T (block q s w t) =
      rp (Path T s) (q^2) ⨾ Path T w ⨾ rp (Path T t) (q^2) := by
  simp only [block,path_append,path_copies,comp_assoc]

variable [Fintype Q]

theorem LocalLE.directed (h : LocalLE T u v) (size : Fintype.card Q ≤ q) :
    Path T (WSA.directed q u u) ≤ Path T (WSA.directed q u v) := by
  simp only [WSA.directed,path_append,path_copies,comp_assoc]
  exact directed_conversion size h.cyclic

theorem LocalLE.forward (h : LocalLE T u v) (size : Fintype.card Q ≤ q) :
    Path T (WSA.forward q u v u) = Path T (WSA.forward q u v v) := by
  simp only [WSA.forward,path_block,path_mid,middle_same]
  exact cyclic_conversion size h.cyclic

theorem LocalLE.backward (h : LocalLE T u v) (size : Fintype.card Q ≤ q) :
    Path T (WSA.backward q u v u) = Path T (WSA.backward q u v v) := by
  simp only [WSA.backward,path_block,path_mid,middle_same]
  exact reverse_conversion size h.cyclic

theorem AgreeEU.directed (h : AgreeEU q u v) :
    PolyLE q (WSA.directed q u u) (WSA.directed q u v) :=
  fun _ _ size _ p ht => (h.localLE size p ht).directed size

theorem AgreeEU.forward (h : AgreeEU q u v) :
    PolyEq q (WSA.forward q u v u) (WSA.forward q u v v) :=
  ⟨fun _ _ size _ p ht => le_of_eq ((h.localLE size p ht).forward size),
   fun _ _ size _ p ht => ge_of_eq ((h.localLE size p ht).forward size)⟩

theorem AgreeEU.backward (h : AgreeEU q u v) :
    PolyEq q (WSA.backward q u v u) (WSA.backward q u v v) :=
  ⟨fun _ _ size _ p ht => le_of_eq ((h.localLE size p ht).backward size),
   fun _ _ size _ p ht => ge_of_eq ((h.localLE size p ht).backward size)⟩

theorem AgreeEU.frame (h : AgreeEU q u v) (s t : Word) : AgreeEU q (s ++ u ++ t) (s ++ v ++ t) := by
  intro Q _ size T e
  simp only [val_append,h Q size T e]

theorem AgreeEU.cat (h : AgreeEU q u v) (g : AgreeEU q s t) :
    AgreeEU q (u ++ s) (v ++ t) := by
  intro Q _ size T e
  rw [val_append,val_append,h Q size T e,g Q size T e]

theorem AgreeEU.symm (h : AgreeEU q u v) : AgreeEU q v u :=
  fun Q _ size T e => (h Q size T e).symm

end
end WSA
