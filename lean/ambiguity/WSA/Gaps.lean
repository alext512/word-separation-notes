import WSA.Width

/-!
Repeated gaps. The same word works for all binary endpoint-unambiguous
tables through degree n. Its spelling and length depend only on n and the list.
-/
namespace WSA
open ReversalCore
open scoped Classical
noncomputable section

variable {Q I : Type} {H G : List Word} {e w g : Word} {b n : ℕ}

def line (e : Word) : List Word → Word
  | [] => e
  | g::gs => e ++ g ++ line e gs

def gapWord (H : List Word) : ℕ → Word
  | 0 => []
  | n+1 => line (gapWord H n) ([]::H)

def Made (H : List Word) (w : Word) (b : ℕ) : Prop :=
  ∃ L : List Word, L ⊆ H ∧ L.flatten = w ∧ L.length < b

def ChainOf (H : List Word) (e w : Word) : Prop :=
  ∃ L : List Word, L ⊆ []::H ∧ line e L = w

theorem Made.nil (H : List Word) : Made H [] 1 :=
  ⟨[],by simp,rfl,by simp⟩

theorem Made.prefix {v : Word} {c : ℕ} (a : Made H e b) (h : g ∈ []::H) (k : Made H v c) :
    Made H (e ++ g ++ v) (b+c) := by
  obtain ⟨l,u,rfl,hl⟩ := a
  obtain ⟨r,z,rfl,hr⟩ := k
  rcases List.mem_cons.mp h with e|m
  · subst g
    exact ⟨l++r,List.append_subset.mpr ⟨u,z⟩,by simp,by rw [List.length_append]; omega⟩
  · refine ⟨l++g::r,List.append_subset.mpr ⟨u,List.cons_subset.mpr ⟨m,z⟩⟩,?_,?_⟩
    · simp [List.append_assoc]
    · rw [List.length_append,List.length_cons]; omega

theorem Made.line (a : Made H e b) (l : G ⊆ []::H) :
    Made H (WSA.line e G) ((G.length+1)*b) := by
  induction G with
  | nil => simpa [WSA.line] using a
  | cons g gs ih =>
    obtain ⟨m,z⟩ := List.cons_subset.mp l
    rw [WSA.line,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact a.prefix m (ih z)

theorem made_gap (H : List Word) (n : ℕ) : Made H (gapWord H n) ((H.length+2)^n) := by
  induction n with
  | zero => rw [pow_zero]; exact .nil H
  | succ n ih =>
    rw [gapWord,pow_succ']
    exact ih.line (List.Subset.refl _)

theorem Made.length {L : ℕ} (a : Made H e b) (l : ∀ w ∈ H, List.length w ≤ L) :
    e.length ≤ b*L := by
  obtain ⟨xs,sub,rfl,len⟩ := a
  apply le_trans _ (Nat.mul_le_mul_right L len.le)
  clear len
  induction xs with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨m,z⟩ := List.cons_subset.mp sub
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih z) (l _ m)

theorem line_append (e : Word) (G : List Word) (g : Word) (K : List Word) :
    line e (G ++ g::K) = line e G ++ g ++ line e K := by
  induction G with
  | nil => rfl
  | cons a t ih => simp only [List.cons_append,line,ih,List.append_assoc]

theorem line_starts (e : Word) (G : List Word) : ∃ t, line e G = e ++ t := by
  cases G with
  | nil => exact ⟨[],(List.append_nil _).symm⟩
  | cons a t => exact ⟨_,List.append_assoc e a _⟩

theorem line_contains (e : Word) (m : g ∈ G) :
    ∃ a b, line e G = a ++ (e ++ g ++ e) ++ b := by
  induction G with
  | nil => simp at m
  | cons t ts ih =>
    rcases List.mem_cons.mp m with eq|m
    · subst t
      obtain ⟨k,h⟩ := line_starts e ts
      exact ⟨[],k,by rw [line,h]; simp [List.append_assoc]⟩
    · obtain ⟨a,b,r⟩ := ih m
      exact ⟨e++t++a,b,by rw [line,r]; simp [List.append_assoc]⟩

theorem ChainOf.refl (H : List Word) (e : Word) : ChainOf H e e :=
  ⟨[],by simp,rfl⟩

theorem ChainOf.join {v : Word} (a : ChainOf H e w) (t : g ∈ []::H)
    (b : ChainOf H e v) : ChainOf H e (w ++ g ++ v) := by
  obtain ⟨L,h,rfl⟩ := a
  obtain ⟨R,k,rfl⟩ := b
  exact ⟨L++g::R,List.append_subset.mpr ⟨h,List.cons_subset.mpr ⟨t,k⟩⟩,
    line_append _ _ _ _⟩

theorem ChainOf.line (a : ChainOf H e w) (l : G ⊆ []::H) :
    ChainOf H e (WSA.line w G) := by
  induction G with
  | nil => exact a
  | cons g gs ih =>
    obtain ⟨m,z⟩ := List.cons_subset.mp l
    exact a.join m (ih z)

theorem gap_chain (H : List Word) {i n : ℕ} (le : i ≤ n) :
    ChainOf H (gapWord H i) (gapWord H n) := by
  induction n,le using Nat.le_induction with
  | base => exact .refl _ _
  | succ n _ ih =>
    rw [gapWord]
    exact ih.line (List.Subset.refl _)

theorem some_plateau (f : ℕ → ℕ) (start : f 0 ≤ n) (last : 0 < f n) :
    ∃ i < n, f i ≤ f (i+1) := by
  by_contra! h
  have low (j : ℕ) (le : j ≤ n) : f j + j ≤ f 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have := h j le
      specialize ih (by omega)
      omega
  have := low n le_rfl
  omega

variable [Fintype Q] [Fintype I] {T : Tab Q} {U : Matrix Q I ℕ} {V : Matrix I Q ℕ}

theorem val_power_gap (h : val T e = U*V) (g : Word) (m : ℕ) :
    val T (e ++ copies (g ++ e) m) = U*(V*val T g*U)^m*V := by
  induction m with
  | zero => simp [h]
  | succ m ih =>
    rw [copies_succ,← List.append_assoc,show e ++ (g ++ e) = e ++ g ++ e from
      (List.append_assoc _ _ _).symm,List.append_assoc (e++g),val_append,ih,
      val_append,h,pow_succ']
    simp only [Matrix.mul_assoc]

theorem plateau_perm (eu : EU T) (h : val T e = U*V)
    (eq : Fintype.card I = width (val T e))
    (level : width (val T e) ≤ width (val T (line e G))) (m : g ∈ G) :
    PermMat (V*val T g*U) := by
  have a : Used U V := used (by rw [← h,eq])
  apply perm_inner a
  · have sub := width_subword T (line_contains e m)
    have low := eq.le.trans (level.trans sub)
    rw [val_append,val_append,h] at low
    simpa only [Matrix.mul_assoc] using low
  · intro k
    rw [← val_power_gap h]
    exact eu _

theorem chain_perm (h : val T e = U*V) (c : ChainOf H e w)
    (perm : ∀ g ∈ []::H, PermMat (V*val T g*U)) :
    ∃ R : Mat I, PermMat R ∧ val T w = U*R*V := by
  obtain ⟨L,sub,rfl⟩ := c
  induction L with
  | nil => exact ⟨1,.one,by simpa only [line,Matrix.mul_one] using h⟩
  | cons g gs ih =>
    obtain ⟨m,z⟩ := List.cons_subset.mp sub
    obtain ⟨R,r,k⟩ := ih z
    refine ⟨_,(perm g m).mul r,?_⟩
    rw [line,val_append,val_append,k,h]
    simp only [Matrix.mul_assoc]

omit [Fintype Q] in
theorem Bits.right_perm {R : Mat I} (b : Bits U) (r : PermMat R) : Bits (U*R) := by
  intro i j
  rw [Matrix.mul_apply,← r.2 j]
  exact Finset.sum_le_sum fun k _ => by
    simpa only [one_mul] using Nat.mul_le_mul_right (R k j) (b i k)

/-- A cut factorization with a permutation after every gap, including the empty one. -/
def ReturnOn (T : Tab Q) (H : List Word) (e : Word) : Prop :=
  val T e = 0 ∨ ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ Fintype.card Q ∧
    ∃ (U : Matrix Q I ℕ) (V : Matrix I Q ℕ), Bits U ∧ Bits V ∧ val T e = U*V ∧
      ∀ g ∈ []::H, PermMat (V*val T g*U)

theorem gap_return (H : List Word) (size : Fintype.card Q ≤ n) (eu : EU T) :
    ReturnOn T H (gapWord H n) := by
  by_cases z : val T (gapWord H n) = 0
  · exact Or.inl z
  obtain ⟨i,lt,level⟩ := some_plateau (fun k => width (val T (gapWord H k)))
    ((width_le _).trans size) (width_pos z)
  obtain ⟨I,f,c,U,V,h⟩ := factor (val T (gapWord H i))
  have a : Used U V := used (by rw [← h,c])
  have b : Bits (U*V) := by rw [← h]; exact eu _
  obtain ⟨bu,bv⟩ := a.bits b
  have perm (g : Word) (m : g ∈ []::H) : PermMat (V*val T g*U) :=
    plateau_perm eu h c level m
  obtain ⟨R,r,eq⟩ := chain_perm h (gap_chain H lt.le) perm
  refine Or.inr ⟨I,f,c.le.trans (width_le _),U*R,V,bu.right_perm r,bv,eq,?_⟩
  intro g m
  rw [← Matrix.mul_assoc]
  exact (perm g m).mul r

/-- Lemma 5. We get a strict length bound even for an empty list. -/
theorem simultaneous_return (H : List Word) (n : ℕ) :
    ∃ e, Made H e ((H.length+2)^n) ∧
      ∀ (Q : Type) [Fintype Q], Fintype.card Q ≤ n → ∀ T : Tab Q, EU T → ReturnOn T H e :=
  ⟨_,made_gap H n,fun _ _ size _ eu => gap_return H size eu⟩

end
end WSA
