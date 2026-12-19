import Returns.Entry
import Finite.Ratio

/-! A common return on a numbered alphabet by a counter and a delimiter.
All protected words have a decoding into whole letters. -/
namespace WordSeparation.Returns
open DFA Finset
open scoped Classical

variable {N n : ℕ}

def token (i : Fin N) : Word := List.replicate i.val false ++ [true]
def family (N : ℕ) : Finset Word := insert [] (univ.image (@token N))

theorem token_mem (i : Fin N) : token i ∈ family N :=
  mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))

theorem family_size (N : ℕ) : (family N).card ≤ N+1 := by
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
  exact card_image_le.trans (by simp)

theorem family_length (N : ℕ) : Short (family N) N := by
  intro w h
  rcases mem_insert.mp h with rfl|a
  · exact Nat.zero_le _
  obtain ⟨i,_,rfl⟩ := mem_image.mp a
  simpa only [token,List.length_append,List.length_replicate,List.length_cons,
    List.length_nil] using i.isLt

theorem decoded {w : Word} (h : Built (acts (family N)) w) :
    ∃ ys : List (Fin N), w = ys.flatMap token ∧ ys.length ≤ w.length := by
  induction h with
  | nil => exact ⟨[],rfl,le_rfl⟩
  | letter a =>
    rcases mem_insert.mp a with rfl|m
    · exact ⟨[],rfl,le_rfl⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact ⟨[i],by simp,by simp [token]⟩
  | cat _ _ ha hb =>
    obtain ⟨u,rfl,hu⟩ := ha
    obtain ⟨v,rfl,hv⟩ := hb
    exact ⟨u++v,(List.flatMap_append ..).symm,by simpa only [List.length_append] using (Nat.add_le_add hu hv)⟩

abbrev Memory (n N : ℕ) := Fin n × Fin N

variable [NeZero N]

def loader (t : Fin N → Fin n → Fin n) : Table (Memory n N)
  | true, (x,i) => (t i x,0)
  | false, (x,i) => (x,i+1)

theorem ticks (t : Fin N → Fin n → Fin n) (x : Fin n) (i : ℕ) :
    run (loader t) (x,0) (List.replicate i false) = (x,(i : Fin N)) := by
  induction i with
  | zero =>
    simp
    apply Fin.ext
    change 0 = 0 % N
    exact (Nat.zero_mod N).symm
  | succ i ih =>
    rw [List.replicate_succ',run_append,ih]
    simp [loader]
    apply Fin.ext
    exact (Nat.add_mod i 1 N).symm

theorem read_token (t : Fin N → Fin n → Fin n) (x : Fin n) (i : Fin N) :
    run (loader t) (x,0) (token i) = (t i x,0) := by
  rw [token,run_append,ticks]
  have e : (i.val : Fin N) = i := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt i.isLt
  rw [e]
  rfl

theorem read_list (t : Fin N → Fin n → Fin n) (x : Fin n) (ys : List (Fin N)) :
    run (loader t) (x,0) (ys.flatMap token) = (ReversalCore.run t ys x,0) := by
  induction ys generalizing x with
  | nil => rfl
  | cons i ys ih =>
    rw [List.flatMap_cons,run_append,read_token,ih]
    rfl

theorem perm_on {P : Fin n → Prop} {g : Fin n → Fin n} (closed : ∀ x, P x → P (g x))
    (inj : ∀ x y, P x → P y → g x = g y → x = y) : ReversalCore.PermOn P g := by
  obtain ⟨f,perm,agree⟩ := ReversalCore.extend_perm (ReversalCore.numbers n) P g closed inj
  refine ⟨closed,inj,?_⟩
  intro y hy
  obtain ⟨a,pos,_,ret⟩ := ReversalCore.period (ReversalCore.numbers n) perm.1 y
  have stay (b : ℕ) : P (ReversalCore.iterate f b y) := by
    induction b with
    | zero => exact hy
    | succ b ih =>
      rw [ReversalCore.iterate,agree _ ih]
      exact closed _ ih
  cases a with
  | zero => omega
  | succ b =>
    refine ⟨_,stay b,?_⟩
    rw [ReversalCore.iterate,agree _ (stay b)] at ret
    exact ret

theorem via_code {ys : List (Fin N)}
    (know : Prevents (Memory n N) (family N) (ys.flatMap token)) :
    ReversalCore.CommonReturn n ys := by
  intro t i
  apply perm_on
  · exact fun _ _ => ⟨_,rfl⟩
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ h
    have e := know (loader t) _ (token_mem i) (x,0) (y,0)
    simp only [run_append,read_list,read_token] at e
    rw [ReversalCore.run_cons,ReversalCore.run_cons] at h
    exact congrArg Prod.fst (e (congrArg (fun z => (z,(0 : Fin N))) h))

end WordSeparation.Returns
