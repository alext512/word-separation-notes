import Std

/-! Finite core brought forward to Lean 4.19.0 from GapCore. -/

/-! ## GapCore.Sums -/

/-! Sums over lists and half-open intervals. All quantities are natural
numbers, with a common scale factor for the reciprocal costs. -/

namespace GapCore

variable {A B : Type} {l m r s : Nat}

def total (xs : List A) (f : A → Nat) := (xs.map f).sum

@[simp] theorem total_nil (f : A → Nat) : total [] f = 0 := rfl
@[simp] theorem total_cons (x : A) (xs : List A) (f : A → Nat) :
    total (x::xs) f = f x + total xs f := by simp [total]

theorem total_append (xs ys : List A) (f : A → Nat) :
    total (xs++ys) f = total xs f + total ys f := by
  induction xs <;> simp [*, Nat.add_assoc]

theorem total_add (xs : List A) (f g : A → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [total_cons,total_cons,total_cons,ih]; omega

theorem total_mul (xs : List A) (c : Nat) (f : A → Nat) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [total_cons,total_cons,ih,Nat.mul_add]

theorem total_const (xs : List A) (c : Nat) : total xs (fun _ => c) = xs.length*c := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [total_cons,List.length_cons,ih,Nat.succ_mul,Nat.add_comm]

theorem total_le {xs : List A} {f g : A → Nat} (h : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [total_cons,total_cons]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem total_congr {xs : List A} {f g : A → Nat} (h : ∀ x ∈ xs, f x = g x) :
    total xs f = total xs g :=
  Nat.le_antisymm (total_le fun x hx => Nat.le_of_eq (h x hx))
    (total_le fun x hx => Nat.le_of_eq (h x hx).symm)

theorem exchange (xs : List A) (ys : List B) (f : A → B → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [total_const]
  | cons x xs ih =>
    rw [total_cons,ih]
    simp only [total_cons]
    rw [total_add]

def slots (l r : Nat) := List.range' l (r-l)
def span (f : Nat → Nat) (l r : Nat) := total (slots l r) f

@[simp] theorem mem_slots {i : Nat} : i ∈ slots l r ↔ l ≤ i ∧ i < r := by
  simp only [slots,List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨j,hj,e⟩
    omega
  · rintro ⟨a,b⟩
    exact ⟨i-l,by omega,by omega⟩

@[simp] theorem slots_len (l r : Nat) : (slots l r).length = r-l := by simp [slots]
@[simp] theorem span_same (f : Nat → Nat) (l : Nat) : span f l l = 0 := by simp [span,slots]
@[simp] theorem span_one (f : Nat → Nat) (l : Nat) : span f l (l+1) = f l := by
  unfold span slots
  rw [show l+1-l=1 by omega]
  simp [List.range'_1_concat]

theorem span_split (f : Nat → Nat) (a : l ≤ m) (b : m ≤ r) :
    span f l r = span f l m + span f m r := by
  unfold span slots
  rw [← total_append]
  have h := List.range'_append (s := l) (m := m-l) (n := r-m) (step := 1)
  rw [Nat.one_mul,Nat.add_sub_of_le a,show m-l+(r-m)=r-l by omega] at h
  rw [h]

theorem span_succ (f : Nat → Nat) (a : l ≤ r) : span f l (r+1) = span f l r + f r := by
  rw [span_split f a (Nat.le_succ r),span_one]

theorem span_mono (f : Nat → Nat) (a : l ≤ m) (b : m ≤ s) (c : s ≤ r) :
    span f m s ≤ span f l r := by
  rw [span_split f a (Nat.le_trans b c),span_split f b c]
  omega

theorem span_add (f g : Nat → Nat) (l r : Nat) :
    span (fun i => f i + g i) l r = span f l r + span g l r := total_add _ _ _

theorem span_mul (c : Nat) (f : Nat → Nat) (l r : Nat) :
    span (fun i => c * f i) l r = c * span f l r := total_mul _ _ _

theorem span_const (c l r : Nat) : span (fun _ => c) l r = (r-l)*c := by
  rw [span,total_const,slots_len]

theorem span_le {f g : Nat → Nat} (h : ∀ i, l ≤ i → i < r → f i ≤ g i) :
    span f l r ≤ span g l r :=
  total_le fun i hi => h i (mem_slots.mp hi).1 (mem_slots.mp hi).2

theorem span_shift (f : Nat → Nat) (d n : Nat) :
    span (fun i => f (i+d)) 0 n = span f d (d+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [span_succ _ (Nat.zero_le n),ih,Nat.add_succ,
      span_succ f (show d ≤ d+n by omega),Nat.add_comm n d]

end GapCore

/-! ## GapCore.Frequencies -/

/-! Local frequency inequality. A group can use only descriptors whose
multiplicity in the whole interval is at least the pivot multiplicity. -/

namespace GapCore

variable {A : Type}

theorem twice_prod (x y : Nat) : 2*(x*y) ≤ x*x + y*y := by
  have sq (a b : Nat) (h : a ≤ b) : 2*(a*b) ≤ a*a + b*b := by
    have e := Nat.mul_le_mul_right (b-a) h
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm b a] at e
    have := Nat.mul_le_mul_left a h
    have := Nat.mul_le_mul_right b h
    omega
  by_cases le : x ≤ y
  · exact sq x y le
  rw [Nat.mul_comm x y,Nat.add_comm]
  exact sq y x (by omega)

theorem cauchy (xs : List A) (f : A → Nat) :
    total xs f * total xs f ≤ xs.length * total xs (fun x => f x * f x) := by
  have one (x : A) :
      2 * (f x * total xs f) ≤ total xs (fun y => f y * f y) + xs.length * (f x * f x) := by
    have h := total_le (xs := xs) (f := fun y => 2 * (f x * f y))
      (g := fun y => f y * f y + f x * f x) (by
        intro y _
        dsimp only
        rw [Nat.add_comm]
        exact twice_prod _ _)
    rw [total_mul,total_mul,total_add,total_const] at h
    exact h
  have both := total_le (xs := xs) (f := fun x => 2 * (f x * total xs f))
    (g := fun x => total xs (fun y => f y * f y) + xs.length * (f x * f x))
    (fun x _ => one x)
  rw [total_mul,total_add,total_const,total_mul] at both
  have trans : total xs (fun x => f x * total xs f) = total xs f * total xs f := by
    simp only [Nat.mul_comm _ (total xs f),total_mul]
  rw [trans] at both
  omega

variable [DecidableEq A] {x : A} {xs ys : List A} {b : Nat}

def uniq : List A → List A
  | [] => []
  | a::as => if a ∈ as then uniq as else a::uniq as

@[simp] theorem mem_uniq : x ∈ uniq xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [uniq]
  | cons a xs ih =>
    rw [uniq]
    by_cases h : a ∈ xs
    · rw [if_pos h,ih,List.mem_cons]
      exact ⟨Or.inr,fun z => z.elim (fun e => e.symm ▸ h) id⟩
    simp [h,ih]

theorem uniq_nodup (xs : List A) : (uniq xs).Nodup := by
  induction xs with
  | nil => simp [uniq]
  | cons x xs ih =>
    rw [uniq]
    split
    · exact ih
    · simp [*,List.nodup_cons]

def unitAt (x y : A) := if x = y then 1 else 0
def freq (xs : List A) (x : A) := total xs (unitAt x)

theorem unitAt_symm (x y : A) : unitAt x y = unitAt y x := by simp [unitAt,eq_comm]

theorem freq_absent (h : x ∉ xs) : freq xs x = 0 := by
  have eq : freq xs x = total xs (fun _ => 0) := by
    apply total_congr
    intro a ha
    exact if_neg (by intro e; exact h (e.symm ▸ ha))
  rw [eq,total_const,Nat.mul_zero]

theorem freq_one (nd : xs.Nodup) (h : x ∈ xs) : freq xs x = 1 := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨avoid,good⟩ := List.nodup_cons.mp nd
    rw [freq,total_cons,← freq]
    rcases List.mem_cons.mp h with e|m
    · subst a
      rw [freq_absent avoid]
      simp [unitAt]
    have ne : x ≠ a := by rintro rfl; exact avoid m
    rw [ih good m]
    simp [unitAt,ne]

theorem support_sum (nd : ys.Nodup) (g : A → Nat) :
    total ys (fun y => g y * freq xs y) =
      total xs (fun x => if x ∈ ys then g x else 0) := by
  have f (y : A) : g y * freq xs y = total xs (fun x => g y * unitAt y x) :=
    (total_mul xs (g y) (unitAt y)).symm
  simp only [f]
  rw [exchange ys xs (fun y x => g y * unitAt y x)]
  apply total_congr
  intro x _
  have sub : total ys (fun y => g y * unitAt y x) = g x * freq ys x := by
    rw [freq,← total_mul]
    apply total_congr
    intro y _
    by_cases eq : y = x
    · simp [eq]
    simp [unitAt,eq,Ne.symm eq]
  rw [sub]
  by_cases h : x ∈ ys
  · rw [freq_one nd h,if_pos h,Nat.mul_one]
  rw [freq_absent h,if_neg h,Nat.mul_zero]

theorem local_frequency (h : ∀ x ∈ xs, b ≤ freq ys x) :
    b * (xs.length * xs.length) ≤ ys.length * total xs (freq xs) := by
  let us := uniq xs
  have nd : us.Nodup := uniq_nodup _
  have limit : total us (freq ys) ≤ ys.length := by
    have eq := support_sum (xs := ys) nd (fun _ => 1)
    simp only [Nat.one_mul] at eq
    rw [eq]
    calc
      _ ≤ total ys (fun _ => 1) := total_le (by intro x _; split <;> omega)
      _ = _ := by simp [total_const]
  have count : b * us.length ≤ ys.length := by
    rw [Nat.mul_comm,← total_const]
    exact Nat.le_trans (total_le fun x hx => h x (mem_uniq.mp hx)) limit
  have sum (g : A → Nat) : total us (fun y => g y * freq xs y) = total xs g := by
    rw [support_sum nd g]
    exact total_congr (fun _ hx => if_pos (mem_uniq.mpr hx))
  have mass : total us (freq xs) = xs.length := by
    simpa [total_const] using sum (fun _ => 1)
  have lower := cauchy us (freq xs)
  rw [mass,sum] at lower
  apply Nat.le_trans (Nat.mul_le_mul_left b lower)
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ count

end GapCore

/-! ## GapCore.Pairs -/

/-! The sum of squared frequencies is the diagonal plus twice the
number of unordered equal pairs. Index each pair by its later slot. -/

namespace GapCore

variable {A : Type} {l r : Nat}

def word (d : Nat → A) (l r : Nat) := (slots l r).map d

@[simp] theorem word_length (d : Nat → A) (l r : Nat) :
    (word d l r).length = r-l := by simp [word]

theorem word_succ (d : Nat → A) (le : l ≤ r) :
    word d l (r+1) = word d l r ++ [d r] := by
  simp only [word,slots,Nat.succ_sub le,List.range'_1_concat,Nat.add_sub_of_le le,
    List.map_append,List.map_cons,List.map_nil]

variable [DecidableEq A]

theorem freq_snoc (xs : List A) (y x : A) :
    freq (xs++[y]) x = freq xs x + unitAt y x := by
  rw [freq,total_append,total_cons,total_nil,Nat.add_zero,unitAt_symm x y]
  rfl

theorem square_snoc (xs : List A) (x : A) :
    total (xs++[x]) (freq (xs++[x])) = total xs (freq xs) + 1 + 2*freq xs x := by
  rw [total_append,total_cons,total_nil,freq_snoc]
  have e : freq (xs++[x]) = fun y => freq xs y + unitAt x y :=
    funext (fun y => freq_snoc xs x y)
  rw [e,total_add,← freq,show unitAt x x = 1 by simp [unitAt]]
  omega

def earlier (d : Nat → A) (l j : Nat) := freq (word d l j) (d j)

theorem earlier_span (d : Nat → A) (l j : Nat) :
    earlier d l j = span (fun i => unitAt (d j) (d i)) l j := by
  simp [earlier,freq,word,span,total,Function.comp_def]

theorem square_count (d : Nat → A) (le : l ≤ r) :
    total (word d l r) (freq (word d l r)) = r-l + 2*span (earlier d l) l r := by
  induction le with
  | refl => simp [word,slots]
  | @step r le ih =>
    rw [word_succ d le,square_snoc,ih,span_succ _ le,earlier,Nat.succ_sub le]
    omega

theorem pair_count (d : Nat → A) (lt : l < r) :
    total (word d l r) (freq (word d l r)) =
      r-l + 2*span (earlier d l) (l+1) r := by
  rw [square_count d (Nat.le_of_lt lt),span_split _ (Nat.le_succ l) lt,span_one,
    earlier_span,span_same,Nat.zero_add]

theorem interval_frequency {b a c : Nat} (d : Nat → A) (lt : l < r)
    (low : ∀ i, l ≤ i → i < r → b ≤ freq (word d a c) (d i)) :
    b * ((r-l)*(r-l)) ≤ (c-a) * (r-l + 2*span (earlier d l) (l+1) r) := by
  have bound : ∀ x ∈ word d l r, b ≤ freq (word d a c) x := by
    intro x h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact low i (mem_slots.mp hi).1 (mem_slots.mp hi).2
  have h := local_frequency bound
  rw [word_length,word_length,pair_count d lt] at h
  exact h

end GapCore

/-! ## GapCore.Clocks -/

/-! A cut at j starts a new piece. Within a piece the observed times
are a translate of the reference times, possibly by a negative offset.
All times are naturals, and translation is expressed by cross addition. -/

namespace GapCore

structure Reports (A : Type) where
  m : Nat
  p : Nat
  ref : Nat → Nat
  observed : Nat → Nat
  desc : Nat → A
  cut : Nat → Bool
  residue : ∀ i j, i < j → j < m → desc i = desc j → observed i % p = observed j % p
  step : ∀ i, i+1 < m → cut (i+1) = false →
    observed i + ref (i+1) = observed (i+1) + ref i

def Scale (m U : Nat) := 0 < U ∧ ∀ d, 0 < d → d ≤ m → d ∣ U

theorem scale_exists (m : Nat) : ∃ U, Scale m U := by
  induction m with
  | zero => exact ⟨1,by decide,by intros; omega⟩
  | succ m ih =>
    obtain ⟨U,hu,h⟩ := ih
    refine ⟨(m+1)*U,Nat.mul_pos (Nat.succ_pos _) hu,?_⟩
    intro d pos le
    by_cases e : d = m+1
    · rw [e]; exact Nat.dvd_mul_right _ _
    exact Nat.dvd_trans (h d pos (by omega)) (Nat.dvd_mul_left _ _)

variable {A : Type} {i j l r U : Nat}

theorem diff_dvd {x y p : Nat} (h : x%p = y%p) : p ∣ y-x := by
  refine ⟨y/p-x/p,?_⟩
  have a := Nat.mod_add_div x p
  have b := Nat.mod_add_div y p
  rw [Nat.mul_sub]
  omega

namespace Reports

def NoCut (P : Reports A) (l r : Nat) := ∀ j, l < j → j < r → P.cut j = false

theorem translate (P : Reports A) (clear : P.NoCut l r) (le : r ≤ P.m)
    (li : l ≤ i) (ij : i ≤ j) (jr : j < r) :
    P.observed i + P.ref j = P.observed j + P.ref i := by
  induction ij with
  | refl => rfl
  | @step j h ih =>
    have e : i ≤ j := h
    have := P.step j (by omega) (clear _ (by omega) jr)
    have := ih (by omega)
    change P.observed i + P.ref (j+1) = P.observed (j+1) + P.ref i
    omega

theorem collision (P : Reports A) (clear : P.NoCut l r) (le : r ≤ P.m)
    (li : l ≤ i) (ij : i < j) (jr : j < r) (eq : P.desc i = P.desc j) :
    P.p ∣ P.ref j - P.ref i := by
  have := P.translate clear le li (Nat.le_of_lt ij) jr
  rw [show P.ref j - P.ref i = P.observed j - P.observed i by omega]
  exact diff_dvd (P.residue i j ij (by omega) eq)

/-- Only used with i < j. The common scale makes the division exact. -/
def weight (P : Reports A) (U j i : Nat) :=
  if P.p ∣ P.ref j - P.ref i then U/(j-i) else 0

def row (P : Reports A) (U j : Nat) := span (P.weight U j) 0 j
def chi (P : Reports A) (U : Nat) := span (P.row U) 0 P.m
def starts (P : Reports A) (i : Nat) := if P.cut i then 1 else 0
def boundaries (P : Reports A) := span P.starts 0 P.m
def cost (P : Reports A) (U j : Nat) := U * P.starts j + 2 * P.row U j

theorem global_cost (P : Reports A) (U : Nat) :
    span (P.cost U) 0 P.m = U * P.boundaries + 2 * P.chi U := by
  unfold cost boundaries chi
  rw [span_add,span_mul,span_mul]

theorem cut_cost (P : Reports A) (U : Nat) (cut : P.cut j = true) : U ≤ P.cost U j := by
  simp [cost,starts,cut]

theorem weight_exact (P : Reports A) (scale : Scale P.m U)
    (ij : i < j) (jm : j < P.m) (hit : P.p ∣ P.ref j - P.ref i) :
    (j-i) * P.weight U j i = U := by
  rw [weight,if_pos hit]
  exact Nat.mul_div_cancel' (scale.2 _ (by omega) (by omega))

variable [DecidableEq A]

theorem earlier_bound (P : Reports A) (scale : Scale P.m U)
    (clear : P.NoCut l r) (le : r ≤ P.m) (lj : l < j) (jr : j < r) :
    U * earlier P.desc l j ≤ (r-l) * P.row U j := by
  rw [earlier_span,← span_mul,row]
  apply Nat.le_trans _ (Nat.mul_le_mul_left (r-l) (span_mono (P.weight U j)
    (Nat.zero_le l) (Nat.le_of_lt lj) (Nat.le_refl j)))
  rw [← span_mul]
  apply span_le
  intro i li ij
  dsimp only [unitAt]
  split
  · next eq =>
      rw [Nat.mul_one]
      have h := P.weight_exact scale ij (by omega) (P.collision clear le li ij jr eq.symm)
      exact Nat.le_trans (Nat.le_of_eq h.symm) (Nat.mul_le_mul_right _ (by omega))
  · simp

theorem pairs_bound (P : Reports A) (scale : Scale P.m U)
    (clear : P.NoCut l r) (le : r ≤ P.m) :
    U * span (earlier P.desc l) (l+1) r ≤ (r-l) * span (P.row U) (l+1) r := by
  rw [← span_mul,← span_mul]
  exact span_le fun _ h e => P.earlier_bound scale clear le h e

end Reports
end GapCore

/-! ## GapCore.Groups -/

/-! A group of s slots with no internal cut costs at most one unit
plus twice the scaled collision rows. Splitting at a cut pays for one
additional group. The first slot of each interval has no internal pairs. -/

namespace GapCore

private theorem scale_pairs {s L b U C W : Nat} (pos : 0 < s)
    (freq : b*(s*s) ≤ L*(s+2*C)) (weights : U*C ≤ s*W) :
    U*b*s ≤ L*(U+2*W) := by
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    U*b*s*s = U*(b*(s*s)) := by ac_rfl
    _ ≤ U*(L*(s+2*C)) := Nat.mul_le_mul_left _ freq
    _ = L*(U*s+2*(U*C)) := by rw [Nat.mul_left_comm U L,Nat.mul_add,Nat.mul_left_comm U 2]
    _ ≤ L*(U*s+2*(s*W)) := Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ weights) _)
    _ = L*(U+2*W)*s := by rw [Nat.mul_assoc L _ s,Nat.add_mul]; ac_rfl

namespace Reports

variable {A : Type} [DecidableEq A] {l r a e b U : Nat}

theorem one_group (P : Reports A) (scale : Scale P.m U)
    (lt : l < r) (le : r ≤ P.m) (clear : P.NoCut l r)
    (low : ∀ i, l ≤ i → i < r → b ≤ freq (word P.desc a e) (P.desc i)) :
    U*b*(r-l) ≤ (e-a) * (U + span (P.cost U) (l+1) r) := by
  have first := scale_pairs (by omega : 0 < r-l) (interval_frequency P.desc lt low)
    (P.pairs_bound scale clear le)
  apply Nat.le_trans first
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_left
  rw [← span_mul]
  exact span_le (fun i _ _ => Nat.le_add_left _ _)

theorem groups (P : Reports A) (scale : Scale P.m U) (lt : l < r) (le : r ≤ P.m)
    (low : ∀ i, l ≤ i → i < r → b ≤ freq (word P.desc a e) (P.desc i)) :
    U*b*(r-l) ≤ (e-a) * (U + span (P.cost U) (l+1) r) := by
  generalize eq : r-l = s
  induction s using Nat.strongRecOn generalizing l r with
  | ind s ih =>
    subst s
    by_cases cut : ∃ j, l < j ∧ j < r ∧ P.cut j = true
    · obtain ⟨j,lj,jr,hj⟩ := cut
      have left := ih (j-l) (by omega) (l := l) (r := j) lj (by omega)
        (fun i li ij => low i li (by omega)) rfl
      have right := ih (r-j) (by omega) (l := j) (r := r) jr le
        (fun i ji ir => low i (by omega) ir) rfl
      rw [show r-l = (j-l)+(r-j) by omega,Nat.mul_add]
      apply Nat.le_trans (Nat.add_le_add left right)
      rw [← Nat.mul_add,span_split _ (show l+1 ≤ j by omega) (Nat.le_of_lt jr),
        span_split _ (show j ≤ j+1 by omega) (show j+1 ≤ r by omega),span_one]
      apply Nat.mul_le_mul_left
      have := P.cut_cost U hj
      omega
    apply P.one_group scale lt le _ low
    intro j lj jr
    cases h : P.cut j with
    | false => rfl
    | true => exact False.elim (cut ⟨j,lj,jr,h⟩)

/-- The looser version allows an empty interval and charges its full span. -/
theorem subinterval (P : Reports A) (scale : Scale P.m U) (le : r ≤ P.m)
    (low : ∀ i, l ≤ i → i < r → b ≤ freq (word P.desc a e) (P.desc i)) :
    U*b*(r-l) ≤ (e-a) * (U + span (P.cost U) l r) := by
  by_cases lt : l < r
  · exact Nat.le_trans (P.groups scale lt le low)
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left
        (span_mono _ (Nat.le_succ l) lt (Nat.le_refl r)) _))
  rw [Nat.sub_eq_zero_of_le (by omega : r ≤ l),Nat.mul_zero]
  exact Nat.zero_le _

end Reports
end GapCore

/-! ## GapCore.Intervals -/

/-! Half-open intervals with a pivot slot. Descendants need only be
nested and short for the local charge inequality. -/

namespace GapCore

structure Interval where
  lo : Nat
  hi : Nat
  pivot : Nat

namespace Interval

def len (I : Interval) := I.hi - I.lo
def left (I : Interval) := I.lo + I.len/4
def right (I : Interval) := I.hi - I.len/4
def Central (I : Interval) := I.left ≤ I.pivot ∧ I.pivot < I.right
def Side (I J : Interval) :=
  (J.lo = I.lo ∧ J.hi = I.pivot) ∨ (J.lo = I.pivot + 1 ∧ J.hi = I.hi)
def Inside (I J : Interval) := I.lo ≤ J.lo ∧ J.lo ≤ J.hi ∧ J.hi ≤ I.hi

variable {I J K : Interval}

theorem Central.pos (h : I.Central) : I.lo < I.hi := by
  unfold Central left right at h
  omega

theorem Central.shrink (h : I.Central) (side : I.Side J) : 4*J.len ≤ 3*I.len := by
  unfold Central left right len at h
  unfold Side at side
  unfold len
  omega

theorem Central.nested (h : I.Central) (side : I.Side J) : I.Inside J := by
  unfold Central left right at h
  unfold Side at side
  unfold Inside
  omega

theorem Inside.trans (h : I.Inside J) (e : J.Inside K) : I.Inside K := by
  unfold Inside at h e ⊢
  omega

theorem survivors (h : I.Central) (sub : I.Inside J) (small : 4*J.len ≤ I.len) :
    I.len ≤ 4*((min I.right J.lo - I.left) + (I.right - max I.left J.hi)) := by
  unfold Central left right len at h
  unfold Inside at sub
  unfold left right len at *
  omega

theorem disjoint (f : Nat → Nat) (sub : I.Inside J) :
    span f I.left (min I.right J.lo) + span f (max I.left J.hi) I.right +
        span f J.lo J.hi ≤ span f I.lo I.hi := by
  obtain ⟨le,mid,ge⟩ := sub
  have lower : I.lo ≤ I.left := Nat.le_add_right _ _
  have upper : I.right ≤ I.hi := Nat.sub_le _ _
  have l : span f I.left (min I.right J.lo) ≤ span f I.lo J.lo := by
    by_cases h : I.left ≤ min I.right J.lo
    · exact span_mono _ lower h (Nat.min_le_right _ _)
    simp [span,slots,Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h)]
  have r : span f (max I.left J.hi) I.right ≤ span f J.hi I.hi := by
    by_cases h : max I.left J.hi ≤ I.right
    · exact span_mono _ (Nat.le_max_right _ _) h upper
    simp [span,slots,Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h)]
  rw [span_split f le (Nat.le_trans mid ge),span_split f mid ge]
  omega

end Interval

namespace Reports

variable {A : Type} [DecidableEq A] {I J : Interval} {U : Nat}

def multiplicity (P : Reports A) (I : Interval) := freq (word P.desc I.lo I.hi) (P.desc I.pivot)

def Minimum (P : Reports A) (I : Interval) :=
  ∀ i, I.left ≤ i → i < I.right →
    P.multiplicity I ≤ freq (word P.desc I.lo I.hi) (P.desc i)

/-- The costs left in J can be carried to the later depth. -/
theorem local_charge (P : Reports A) (scale : Scale P.m U) (le : I.hi ≤ P.m)
    (center : I.Central) (low : P.Minimum I) (sub : I.Inside J) (small : 4*J.len ≤ I.len) :
    U * P.multiplicity I + 4*span (P.cost U) J.lo J.hi ≤
      4*(2*U + span (P.cost U) I.lo I.hi) := by
  let f := P.cost U
  have high : I.right ≤ P.m := Nat.le_trans (Nat.sub_le _ _) le
  have left := P.subinterval scale (Nat.le_trans (Nat.min_le_left I.right J.lo) high)
    (fun i (h : I.left ≤ i) hi => low i h (Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)))
  have right := P.subinterval scale high
    (fun i (h : max I.left J.hi ≤ i) hi => low i (Nat.le_trans (Nat.le_max_left _ _) h) hi)
  have both := Nat.add_le_add left right
  rw [← Nat.mul_add,← Nat.mul_add] at both
  let c := span f I.left (min I.right J.lo) + span f (max I.left J.hi) I.right
  have bound : U * P.multiplicity I ≤ 4*(2*U + c) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < I.len from Nat.sub_pos_of_lt center.pos)
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Interval.survivors center sub small))
    rw [Nat.mul_left_comm _ 4]
    apply Nat.le_trans (Nat.mul_le_mul_left _ both)
    rw [Nat.mul_assoc 4 _ I.len,Nat.mul_comm _ I.len]
    unfold Interval.len c f
    rw [show 2*U=U+U by omega]
    exact Nat.le_of_eq (by ac_rfl)
  have disjoint := Interval.disjoint f sub
  unfold c f at *
  omega

end Reports
end GapCore

/-! ## GapCore.Chains -/

/-! The depth-i charge leaves the depth-(i+5) cost unused.
Summation cancels everything beyond the first five costs. -/

namespace GapCore

private theorem telescoping (D U cap : Nat) (b c : Nat → Nat)
    (bound : ∀ i, c i ≤ cap)
    (localBound : ∀ i, i < D → U*b i + 4*c (i+5) ≤ 4*(2*U+c i)) :
    U*span b 0 D ≤ 4*(2*D*U+5*cap) := by
  have sum := span_le (l := 0) (r := D) (f := fun i => U*b i + 4*c (i+5))
    (g := fun i => 4*(2*U+c i)) (fun i _ h => localBound i h)
  rw [span_add,span_mul,span_mul,span_shift,span_mul,span_add,span_const,Nat.sub_zero] at sum
  have top := span_le (l := 0) (r := 5) (g := fun _ => cap) (f := c) (fun i _ _ => bound i)
  rw [span_const,Nat.sub_zero] at top
  have full : span c 0 D ≤ span c 0 (5+D) :=
    span_mono _ (Nat.zero_le _) (Nat.zero_le _) (by omega)
  rw [span_split c (show 0 ≤ 5 by decide) (show 5 ≤ 5+D by omega)] at full
  rw [show D*(2*U) = 2*D*U by ac_rfl] at sum
  omega

variable {A : Type} [DecidableEq A] {P : Reports A} {U D i : Nat} {I : Nat → Interval}

structure Chain (P : Reports A) (D : Nat) (I : Nat → Interval) : Prop where
  start : 0 < D → (I 0).lo = 0 ∧ (I 0).hi = P.m
  center : ∀ i, i < D → (I i).Central
  minimum : ∀ i, i < D → P.Minimum (I i)
  next : ∀ i, i+1 < D → (I i).Side (I (i+1))

namespace Chain

theorem bounded (C : Chain P D I) (h : i < D) : (I i).hi ≤ P.m := by
  induction i with
  | zero => exact Nat.le_of_eq (C.start h).2
  | succ i ih =>
    have e := (C.center i (by omega)).nested (C.next i h)
    exact Nat.le_trans e.2.2 (ih (by omega))

theorem descend (C : Chain P D I) (h : i+5 < D) :
    (I i).Inside (I (i+5)) ∧ 4*(I (i+5)).len ≤ (I i).len := by
  have sub (j : Nat) (hj : j+1 < D) := (C.center j (by omega)).nested (C.next j hj)
  have short (j : Nat) (hj : j+1 < D) := (C.center j (by omega)).shrink (C.next j hj)
  refine ⟨(sub i (by omega)).trans ((sub (i+1) (by omega)).trans
    ((sub (i+2) (by omega)).trans ((sub (i+3) (by omega)).trans (sub (i+4) h)))),?_⟩
  have := short i (by omega)
  have := short (i+1) (by omega)
  have := short (i+1+1) (by omega)
  have := short (i+1+1+1) (by omega)
  have := short (i+1+1+1+1) h
  change 4*(I (i+1+1+1+1+1)).len ≤ (I i).len
  omega

/-- At most five levels for every bit of a size bound, plus a final block. -/
theorem depth (C : Chain P D I) {e : Nat} (cap : P.m < 2^e) : D ≤ 5*e := by
  have aux (j : Nat) (h : 5*j < D) : 2^j * (I (5*j)).len ≤ P.m := by
    induction j with
    | zero =>
      rw [Nat.pow_zero,Nat.one_mul]
      exact Nat.le_trans (Nat.sub_le _ _) (C.bounded h)
    | succ j ih =>
      rw [Nat.mul_succ] at h ⊢
      have step := (C.descend h).2
      have small : 2 * (I (5*j+5)).len ≤ (I (5*j)).len := by omega
      rw [Nat.pow_succ,Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ small) (ih (by omega))
  apply Nat.le_of_not_gt
  intro long
  have positive : 0 < (I (5*e)).len := Nat.sub_pos_of_lt (C.center _ long).pos
  have bound := Nat.le_trans (Nat.le_mul_of_pos_right _ positive) (aux e long)
  omega

end Chain

/-- The exact integer-scaled bound. A cut at position zero is harmless. -/
theorem summed_multiplicity (C : Chain P D I) (scale : Scale P.m U) :
    U * span (fun i => P.multiplicity (I i)) 0 D ≤
      4*((2*D + 5*P.boundaries)*U + 10*P.chi U) := by
  let c (i : Nat) := if i < D then span (P.cost U) (I i).lo (I i).hi else 0
  have upper (i : Nat) : c i ≤ span (P.cost U) 0 P.m := by
    unfold c
    split
    · next hi =>
        exact span_mono _ (Nat.zero_le _) (Nat.le_of_lt (C.center i hi).pos) (C.bounded hi)
    · exact Nat.zero_le _
  have localBound (i : Nat) (hi : i < D) :
      U * P.multiplicity (I i) + 4*c (i+5) ≤ 4*(2*U+c i) := by
    unfold c
    rw [if_pos hi]
    have localStep {J} := P.local_charge (J := J) scale (C.bounded hi) (C.center i hi)
      (C.minimum i hi)
    by_cases future : i+5 < D
    · rw [if_pos future]
      exact localStep (C.descend future).1 (C.descend future).2
    rw [if_neg future]
    let J : Interval := ⟨(I i).lo,(I i).lo,0⟩
    have sub : (I i).Inside J :=
      ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_of_lt (C.center i hi).pos⟩
    have e := localStep sub (by simp [J,Interval.len])
    simpa [J] using e
  have res := telescoping D U _ (fun i => P.multiplicity (I i)) c upper localBound
  rw [P.global_cost] at res
  rw [Nat.add_mul,Nat.mul_assoc 5 P.boundaries U,Nat.mul_comm P.boundaries U]
  omega

theorem logarithmic_chain {e r x : Nat} (C : Chain P D I) (scale : Scale P.m U)
    (depth : P.m < 2^e) (cuts : P.boundaries ≤ r) (collisions : P.chi U ≤ x*U) :
    span (fun i => P.multiplicity (I i)) 0 D ≤ 4*(10*e + 5*r + 10*x) := by
  apply Nat.le_of_mul_le_mul_left _ scale.1
  apply Nat.le_trans (summed_multiplicity C scale)
  have size := C.depth depth
  rw [Nat.mul_left_comm U 4,Nat.mul_add U,Nat.mul_comm U (10*e+5*r),
    Nat.mul_left_comm U 10,Nat.mul_comm U x]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
    (Nat.mul_le_mul_left _ collisions))

end GapCore

/-! ## GapCore.GapErrors -/

/-! Translate the charge model to the original and observed gap lists.
The number of breaks can be taken to be exactly the gap-error count. -/

namespace GapCore

def gap (t : Nat → Nat) (i : Nat) := t (i+1) - t i

def errors (m : Nat) (a b : Nat → Nat) :=
  span (fun i => if gap a i = gap b i then 0 else 1) 0 (m-1)

def Increasing (m : Nat) (t : Nat → Nat) := ∀ i, i+1 < m → t i < t (i+1)

def cuts (a b : Nat → Nat) : Nat → Bool
  | 0 => false
  | i+1 => decide (gap a i ≠ gap b i)

variable {A : Type} {m p U x e r D : Nat} {a b : Nat → Nat} {d : Nat → A}

def Respects (m p : Nat) (b : Nat → Nat) (d : Nat → A) :=
  ∀ i j, i < j → j < m → d i = d j → b i % p = b j % p

def fromGaps (ref : Increasing m a) (obs : Increasing m b) (ok : Respects m p b d) :
    Reports A where
  m := m
  p := p
  ref := a
  observed := b
  desc := d
  cut := cuts a b
  residue := ok
  step i hi no := by
    have := ref i hi
    have := obs i hi
    simp [cuts,gap] at no
    omega

theorem boundaries_eq_errors (ref : Increasing m a) (obs : Increasing m b)
    (ok : Respects m p b d) : (fromGaps ref obs ok).boundaries = errors m a b := by
  let P := fromGaps ref obs ok
  have ec (i) : P.starts (i+1) = if gap a i = gap b i then 0 else 1 := by
    by_cases h : gap a i = gap b i <;> simp [P,Reports.starts,fromGaps,cuts,h]
  by_cases zero : m = 0
  · subst m
    simp [Reports.boundaries,fromGaps,errors]
  change span P.starts 0 m = _
  rw [span_split _ (show 0 ≤ 1 by decide) (by omega),span_one]
  have ez : P.starts 0 = 0 := rfl
  rw [ez,Nat.zero_add,show span P.starts 1 m =
    span (fun i => P.starts (i+1)) 0 (m-1) by
      rw [span_shift,Nat.add_sub_of_le (show 1 ≤ m by omega)]]
  simp only [ec,errors]

/-- The extra label in v1 is unrestricted. In v2 the special report is
separate and all real reports are described by their residues. -/
theorem labelled {B : Type} (label : Nat → B) (b : Nat → Nat) (p m : Nat) :
    Respects m p b (fun i => (label i,b i % p)) :=
  fun _ _ _ _ eq => congrArg Prod.snd eq

theorem special (b : Nat → Nat) (p m : Nat) (atZero : Bool) :
    Respects m p b (fun i => if atZero && i == 0 then none else some (b i % p)) := by
  intro i j ij _ eq
  have ne : j ≠ 0 := by omega
  simp [ne] at eq
  exact eq.2

variable [DecidableEq A] {I : Nat → Interval}

theorem gap_chain (ref : Increasing m a) (obs : Increasing m b)
    (ok : Respects m p b d) (chain : Chain (fromGaps ref obs ok) D I)
    (scale : Scale m U) (broken : errors m a b ≤ r)
    (collision : (fromGaps ref obs ok).chi U ≤ x*U) :
    span (fun i => freq (word d (I i).lo (I i).hi) (d (I i).pivot)) 0 D ≤
      4*(2*D + 5*r + 10*x) := by
  have le := summed_multiplicity chain (U := U) scale
  rw [boundaries_eq_errors] at le
  apply Nat.le_of_mul_le_mul_left _ scale.1
  apply Nat.le_trans le
  rw [Nat.mul_left_comm U 4,Nat.mul_add U,Nat.mul_comm U (2*D+5*r),
    Nat.mul_left_comm U 10,Nat.mul_comm U x]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
    (Nat.mul_le_mul_left _ collision))

private theorem minimize (Q : Nat → Prop) (h : ∃ n, Q n) : ∃ n, Q n ∧ ∀ j, Q j → n ≤ j := by
  obtain ⟨n,h⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : ∃ j < n, Q j
    · obtain ⟨j,lt,q⟩ := small
      exact ih j lt q
    exact ⟨n,h,fun i q => Nat.le_of_not_gt (fun lt => small ⟨i,lt,q⟩)⟩

theorem pivot_exists (P : Reports A) {l r : Nat} (h : l < r) :
    ∃ j, (Interval.mk l r j).Central ∧ P.Minimum ⟨l,r,j⟩ := by
  let Q (n : Nat) := ∃ i, (Interval.mk l r i).Central ∧ P.multiplicity ⟨l,r,i⟩ = n
  have someQ : ∃ n, Q n := by
    refine ⟨_,l+(r-l)/4,?_,rfl⟩
    simp only [Interval.Central,Interval.left,Interval.right,Interval.len]
    omega
  obtain ⟨n,⟨j,central,eq⟩,le⟩ := minimize Q someQ
  refine ⟨j,central,?_⟩
  intro i lo hi
  rw [eq]
  exact le _ ⟨i,⟨lo,hi⟩,rfl⟩

end GapCore

/-! ## GapCore.Traces -/

/-! Any deterministic collection of probes is allowed. Probes inspect
descriptors only. Reports can carry arbitrary payloads such as timestamps
or original indices. At a retained position we copy the entire report. -/

namespace GapCore

abbrev Family (K : Type) := K → Prop

def Sub {K : Type} (R S : Family K) := ∀ p, R p → S p
def Join {K : Type} (R T : Family K) : Family K := fun p => R p ∨ T p
def AddOne {K : Type} (R : Family K) (p : K) : Family K := fun q => R q ∨ q = p

structure Probes (A K Q : Type) where
  init : K → Q
  step : K → A → Q → Q

namespace Probes

variable {A K Q X : Type} (M : Probes A K Q) {R S : Family K}

def next (s : K → Q) (a : A) (p : K) := M.step p a (s p)

def change (R : Family K) (s : K → Q) (a : A) :=
  ∃ p, R p ∧ M.next s a p ≠ s p

def read : (K → Q) → List A → K → Q
  | s, [] => s
  | s, a::w => read (M.next s a) w

noncomputable def traceFrom (R : Family K) (lab : X → A) :
    (K → Q) → List X → List X := by
  classical
  exact fun s w => w.foldr (fun x f t => if M.change R t (lab x) then
      x :: f (M.next t (lab x)) else f (M.next t (lab x))) (fun _ => []) s

noncomputable def trace (R : Family K) (lab : X → A) (w : List X) :=
  M.traceFrom R lab M.init w

noncomputable def profile (R : Family K) (w : List A) := M.trace R id w

@[simp] theorem from_nil (R : Family K) (lab : X → A) (s : K → Q) :
    M.traceFrom R lab s [] = [] := rfl

theorem from_cons (R : Family K) (lab : X → A) (s : K → Q) (x : X) (w : List X)
    [Decidable (M.change R s (lab x))] :
    M.traceFrom R lab s (x::w) =
      if M.change R s (lab x) then x :: M.traceFrom R lab (M.next s (lab x)) w
      else M.traceFrom R lab (M.next s (lab x)) w := by
  classical
  by_cases h : M.change R s (lab x) <;> simp [traceFrom,h]

theorem from_append (R : Family K) (lab : X → A) (s : K → Q) (v w : List X) :
    M.traceFrom R lab s (v++w) =
      M.traceFrom R lab s v ++ M.traceFrom R lab (M.read s (v.map lab)) w := by
  classical
  induction v generalizing s with
  | nil => rfl
  | cons x v ih =>
    rw [List.cons_append,from_cons,from_cons,ih,List.map_cons,read]
    split <;> rfl

theorem descriptors (R : Family K) (lab : X → A) (s : K → Q) (w : List X) :
    (M.traceFrom R lab s w).map lab = M.traceFrom R id s (w.map lab) := by
  classical
  induction w generalizing s with
  | nil => rfl
  | cons x w ih =>
    rw [from_cons,List.map_cons,from_cons,id_eq]
    split <;> simp [ih]

theorem profile_map (R : Family K) (lab : X → A) (w : List X) :
    (M.trace R lab w).map lab = M.profile R (w.map lab) :=
  M.descriptors R lab M.init w

def Agree (R : Family K) (s t : K → Q) := ∀ p, R p → s p = t p

theorem next_agree {s t : K → Q} (h : Agree R s t) (a : A) :
    Agree R (M.next s a) (M.next t a) :=
  fun p hp => congrArg (M.step p a) (h p hp)

theorem change_iff {s t : K → Q} (h : Agree R s t) (a : A) :
    M.change R s a ↔ M.change R t a := by
  constructor
  · rintro ⟨p,hp,e⟩
    exact ⟨p,hp,by rwa [← M.next_agree h a p hp,← h p hp]⟩
  · rintro ⟨p,hp,e⟩
    exact ⟨p,hp,by rwa [M.next_agree h a p hp,h p hp]⟩

theorem change_sub {s : K → Q} {a : A} (sub : Sub R S) (h : M.change R s a) :
    M.change S s a := by
  obtain ⟨p,hp,e⟩ := h
  exact ⟨p,sub p hp,e⟩

theorem unchanged {s : K → Q} {a : A} (skip : ¬ M.change R s a) :
    Agree R (M.next s a) s :=
  fun p hp => Classical.byContradiction (fun e => skip ⟨p,hp,e⟩)

/-- Both the projected reports and the final states are preserved. -/
theorem project_from (sub : Sub R S) (lab : X → A) (s t : K → Q)
    (h : Agree R s t) (w : List X) :
    M.traceFrom R lab t (M.traceFrom S lab s w) = M.traceFrom R lab s w ∧
    Agree R (M.read s (w.map lab)) (M.read t ((M.traceFrom S lab s w).map lab)) := by
  classical
  induction w generalizing s t with
  | nil => exact ⟨rfl,h⟩
  | cons x w ih =>
    by_cases keep : M.change S s (lab x)
    · rw [from_cons,if_pos keep,from_cons,from_cons,List.map_cons,List.map_cons,read,read]
      obtain ⟨tr,endState⟩ := ih _ _ (M.next_agree h (lab x))
      rw [← M.change_iff h (lab x),tr]
      exact ⟨rfl,endState⟩
    have skip : ¬ M.change R s (lab x) := fun c => keep (M.change_sub sub c)
    have old : Agree R (M.next s (lab x)) t := fun p hp =>
      (M.unchanged skip p hp).trans (h p hp)
    rw [from_cons,if_neg keep,from_cons,if_neg skip,List.map_cons,read]
    exact ih _ _ old

theorem project (sub : Sub R S) (lab : X → A) (w : List X) :
    M.trace R lab (M.trace S lab w) = M.trace R lab w :=
  (M.project_from sub lab M.init M.init (fun _ _ => rfl) w).1

theorem profile_project (sub : Sub R S) (w : List A) :
    M.profile R (M.profile S w) = M.profile R w :=
  M.project sub id w

theorem final_agree (sub : Sub R S) (w : List A) :
    Agree R (M.read M.init w) (M.read M.init (M.profile S w)) := by
  simpa only [List.map_id,profile,trace] using
    (M.project_from sub id M.init M.init (fun _ _ => rfl) w).2

end Probes
end GapCore

/-! ## GapCore.Ranks -/

/-! Ranks count earlier kept positions. They distinguish occurrences
even when arbitrarily many reports have the same descriptor. -/

namespace GapCore.Probes

variable {A K Q X : Type} (M : Probes A K Q) {R S : Family K} {w : List A} {i j k : Nat}

def Kept (R : Family K) (w : List A) (i : Nat) :=
  ∃ a, w[i]? = some a ∧ M.change R (M.read M.init (w.take i)) a

noncomputable def rank (R : Family K) (w : List A) (i : Nat) :=
  (M.profile R (w.take i)).length

def Slot (R : Family K) (w : List A) (j i : Nat) :=
  M.Kept R w i ∧ M.rank R w i = j

theorem kept_lt (h : M.Kept R w i) : i < w.length := by
  obtain ⟨_,eq,_⟩ := h
  exact (List.getElem?_eq_some_iff.mp eq).choose

theorem kept_sub (sub : Sub R S) (h : M.Kept R w i) : M.Kept S w i := by
  obtain ⟨a,e,c⟩ := h
  exact ⟨a,e,M.change_sub sub c⟩

@[simp] theorem rank_zero (R : Family K) (w : List A) : M.rank R w 0 = 0 := by
  unfold rank
  rw [List.take_zero]
  rfl

@[simp] theorem rank_full (R : Family K) (w : List A) :
    M.rank R w w.length = (M.profile R w).length := by simp [rank]

theorem rank_step (R : Family K) (w : List A) (i : Nat) [Decidable (M.Kept R w i)] :
    M.rank R w (i+1) = M.rank R w i + if M.Kept R w i then 1 else 0 := by
  classical
  by_cases lt : i < w.length
  · have eq : M.Kept R w i ↔ M.change R (M.read M.init (w.take i)) w[i] := by
      simp [Kept,List.getElem?_eq_getElem lt]
    unfold rank profile trace
    rw [List.take_succ_eq_append_getElem lt,from_append,List.length_append,from_cons]
    simp only [List.map_id,id_eq,from_nil,eq]
    split <;> simp
  have no : ¬ M.Kept R w i := fun h => lt (M.kept_lt h)
  simp [rank,no,List.take_of_length_le (show w.length ≤ i by omega),
    List.take_of_length_le (show w.length ≤ i+1 by omega)]

theorem rank_kept (h : M.Kept R w i) :
    M.rank R w (i+1) = M.rank R w i + 1 := by
  classical
  rw [M.rank_step,if_pos h]

theorem rank_mono (R : Family K) (w : List A) (le : i ≤ j) :
    M.rank R w i ≤ M.rank R w j := by
  classical
  induction le with
  | refl => exact Nat.le_refl _
  | @step j h ih =>
    rw [M.rank_step]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem rank_strict (h : M.Kept R w i) (lt : i < j) : M.rank R w i < M.rank R w j := by
  change M.rank R w i + 1 ≤ M.rank R w j
  rw [← M.rank_kept h]
  exact M.rank_mono R w lt

theorem rank_lt (h : M.Kept R w i) : M.rank R w i < (M.profile R w).length := by
  rw [← M.rank_full]
  exact M.rank_strict h (M.kept_lt h)

theorem slot_unique (x : M.Slot R w j i) (y : M.Slot R w j k) : i = k := by
  obtain ⟨hx,ex⟩ := x
  obtain ⟨hy,ey⟩ := y
  by_cases h : i < k
  · have := M.rank_strict hx h; omega
  by_cases e : k < i
  · have := M.rank_strict hy e; omega
  omega

theorem slot_exists (h : j < (M.profile R w).length) : ∃ i, M.Slot R w j i := by
  classical
  have aux (n : Nat) (lt : j < M.rank R w n) : ∃ i, M.Slot R w j i := by
    induction n with
    | zero => simp at lt
    | succ n ih =>
      rw [M.rank_step] at lt
      by_cases small : j < M.rank R w n
      · exact ih small
      split at lt
      · next h => exact ⟨n,h,by omega⟩
      · omega
  exact aux w.length (by rwa [M.rank_full])

theorem profile_take (R : Family K) (w : List A) (i : Nat) :
    (M.profile R w).take (M.rank R w i) = M.profile R (w.take i) := by
  have eq : M.profile R w = M.profile R (w.take i) ++
      M.traceFrom R id (M.read M.init (w.take i)) (w.drop i) := by
    have e := M.from_append R id M.init (w.take i) (w.drop i)
    rw [List.take_append_drop,List.map_id] at e
    exact e
  rw [eq]
  exact List.take_left

theorem profile_value (h : M.Kept R w i) : (M.profile R w)[M.rank R w i]? = w[i]? := by
  classical
  have lt := M.kept_lt h
  obtain ⟨a,e,hc⟩ := h
  rw [List.getElem?_eq_getElem lt] at e
  obtain rfl := Option.some.inj e
  have split := M.from_append R id M.init (w.take i) (w.drop i)
  rw [List.take_append_drop,List.map_id,List.drop_eq_getElem_cons lt,from_cons] at split
  simp only [id_eq,if_pos hc] at split
  unfold rank profile trace
  rw [split,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,
    List.getElem?_cons_zero,List.getElem?_eq_getElem lt]

theorem trace_value (lab : X → A) (z : List X) (h : M.Kept R (z.map lab) i) :
    (M.trace R lab z)[M.rank R (z.map lab) i]? = z[i]? := by
  classical
  have lt : i < z.length := by simpa using M.kept_lt h
  have dec : M.change R (M.read M.init ((z.take i).map lab)) (lab z[i]) := by
    obtain ⟨a,e,hc⟩ := h
    rw [List.getElem?_map,List.getElem?_eq_getElem lt] at e
    rw [List.map_take]
    exact (show lab z[i] = a from Option.some.inj e).symm ▸ hc
  have pos : M.rank R (z.map lab) i = (M.traceFrom R lab M.init (z.take i)).length := by
    rw [rank,← List.map_take,← M.profile_map,List.length_map]
    rfl
  have split := M.from_append R lab M.init (z.take i) (z.drop i)
  rw [List.take_append_drop,List.drop_eq_getElem_cons lt,from_cons,if_pos dec] at split
  rw [trace,split,pos,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,
    List.getElem?_cons_zero,List.getElem?_eq_getElem lt]

theorem projected_rank (sub : Sub R S) (w : List A) (i : Nat) :
    M.rank R (M.profile S w) (M.rank S w i) = M.rank R w i := by
  rw [rank,M.profile_take,M.profile_project sub]
  rfl

theorem projected_kept (sub : Sub R S) (h : M.Kept S w i) :
    M.Kept R (M.profile S w) (M.rank S w i) ↔ M.Kept R w i := by
  unfold Kept
  rw [M.profile_value h,M.profile_take]
  simp only [M.change_iff (M.final_agree sub (w.take i))]

theorem projected_slot (sub : Sub R S) (h : M.Slot R w j i) :
    M.Slot R (M.profile S w) j (M.rank S w i) :=
  ⟨(M.projected_kept sub (M.kept_sub sub h.1)).mpr h.1,
    (M.projected_rank sub w i).trans h.2⟩

end GapCore.Probes

/-! ## GapCore.Adjacency -/

/-! Each added probe must give the same entire joint descriptor trace
with the base as on the reference. There is no assumption of agreement
for the union of all additions. -/

namespace GapCore

variable {K : Type} {R T : Family K} {p : K}

theorem sub_join (R T : Family K) : Sub R (Join R T) := fun _ h => .inl h
theorem sub_add (R : Family K) (p : K) : Sub R (AddOne R p) := fun _ h => .inl h
theorem add_join (R : Family K) (h : T p) : Sub (AddOne R p) (Join R T) := by
  intro q hq
  rcases hq with r | rfl
  · exact .inl r
  exact .inr h

namespace Probes

variable {A Q : Type} (M : Probes A K Q) {V Z w : List A} {j i a b : Nat}

def Protected (R : Family K) (w : List A) (j k : Nat) :=
  M.Slot R w j k ∧ M.Slot R w (j+1) (k+1)

structure Matches (R T : Family K) (V Z : List A) : Prop where
  base : M.profile R Z = M.profile R V
  joint : ∀ p, T p → M.profile (AddOne R p) Z = M.profile (AddOne R p) V

theorem slot_order (left : M.Slot R w j a) (right : M.Slot R w (j+1) b) : a < b := by
  apply Nat.lt_of_not_ge
  intro le
  have cmp := M.rank_mono R w le
  rw [left.2,right.2] at cmp
  omega

theorem joint_positions {S : Family K} (sub : Sub R S) (eq : M.profile S Z = M.profile S V)
    (z : M.Slot R Z j a) (v : M.Slot R V j i) :
    M.rank S Z a = M.rank S V i := by
  have lhs := M.projected_slot sub z
  rw [eq] at lhs
  exact M.slot_unique lhs (M.projected_slot sub v)

theorem no_middle {S : Family K} (sub : Sub R S) (eq : M.profile S Z = M.profile S V)
    (ref : M.Protected R V j i) (left : M.Slot R Z j a) (right : M.Slot R Z (j+1) b)
    (x : Nat) (ax : a < x) (xb : x < b) : ¬ M.Kept S Z x := by
  intro kept
  have one := M.rank_strict (M.kept_sub sub left.1) ax
  have two := M.rank_strict kept xb
  rw [M.joint_positions sub eq left ref.1] at one
  rw [M.joint_positions sub eq right ref.2,M.rank_kept (M.kept_sub sub ref.1.1)] at two
  omega

theorem union_empty (matchAll : M.Matches R T V Z) (ref : M.Protected R V j i)
    (left : M.Slot R Z j a) (right : M.Slot R Z (j+1) b)
    (x : Nat) (ax : a < x) (xb : x < b) : ¬ M.Kept (Join R T) Z x := by
  rintro ⟨c,eq,p,(base|extra),changed⟩
  · exact M.no_middle (fun _ z => z) matchAll.base ref left right x ax xb
      ⟨c,eq,p,base,changed⟩
  exact M.no_middle (sub_add R p) (matchAll.joint p extra) ref left right x ax xb
    ⟨c,eq,p,.inr rfl,changed⟩

theorem constant_rank (a b : Nat) (le : a ≤ b) (no : ∀ x, a ≤ x → x < b → ¬ M.Kept R w x) :
    M.rank R w b = M.rank R w a := by
  classical
  induction le with
  | refl => rfl
  | @step b h ih =>
    rw [M.rank_step,if_neg (no b h (Nat.lt_succ_self _)),Nat.add_zero]
    exact ih fun x hx lt => no x hx (Nat.lt_succ_of_lt lt)

/-- The positions in Z need not be consecutive. They are consecutive
in the enlarged trace, with their original base ranks unchanged. -/
theorem protected_gap (matchAll : M.Matches R T V Z) (ref : M.Protected R V j i)
    (left : M.Slot R Z j a) (right : M.Slot R Z (j+1) b) :
    M.rank (Join R T) Z b = M.rank (Join R T) Z a + 1 ∧
    M.Protected R (M.profile (Join R T) Z) j (M.rank (Join R T) Z a) := by
  have sub := sub_join R T
  have adj := M.constant_rank (a+1) b (M.slot_order left right)
    (M.union_empty matchAll ref left right)
  rw [M.rank_kept (M.kept_sub sub left.1)] at adj
  exact ⟨adj,M.projected_slot sub left,by rw [← adj]; exact M.projected_slot sub right⟩

/-- Only the original protected pair and the descriptor trace tests
are inputs. The corresponding positions in Z are obtained internally. -/
theorem adjacency (matchAll : M.Matches R T V Z) (ref : M.Protected R V j i) :
    ∃ k, M.Protected R (M.profile (Join R T) Z) j k := by
  have room : j+1 < (M.profile R Z).length := by
    rw [matchAll.base,← ref.2.2]
    exact M.rank_lt ref.2.1
  obtain ⟨a,left⟩ := M.slot_exists (by omega : j < (M.profile R Z).length)
  obtain ⟨b,right⟩ := M.slot_exists room
  exact ⟨_,(M.protected_gap matchAll ref left right).2⟩

theorem original_pair (first : M.Kept R V i) (second : M.Kept R V (i+1)) :
    M.Protected R V (M.rank R V i) i :=
  ⟨⟨first,rfl⟩,second,M.rank_kept first⟩

end Probes
end GapCore

/-! ## GapCore.FixedTrace -/

/-! A fixed enlarged descriptor word identifies the base ranks of all
tested pairs. No equality of timestamps between different streams is used. -/

namespace GapCore.Probes

variable {A K Q X : Type} (M : Probes A K Q) {R S T : Family K} {V Z w : List A} {j k : Nat}

def Trimmed (R : Family K) (w : List A) :=
  M.Kept R w 0 ∧ M.Kept R w (w.length-1)

theorem trimmed_sub (sub : Sub R S) (h : M.Trimmed R w) : M.Trimmed S w :=
  ⟨M.kept_sub sub h.1,M.kept_sub sub h.2⟩

theorem last_rank (endKept : M.Kept S w (w.length-1)) :
    M.rank S w (w.length-1) = (M.profile S w).length-1 := by
  have pos := M.kept_lt endKept
  have h := M.rank_kept endKept
  rw [Nat.sub_add_cancel (by omega : 1 ≤ w.length),M.rank_full] at h
  omega

theorem trimmed_projection (sub : Sub R S) :
    M.Trimmed R w ↔ M.Trimmed S w ∧ M.Trimmed R (M.profile S w) := by
  have iff (h : M.Trimmed S w) : M.Trimmed R w ↔ M.Trimmed R (M.profile S w) := by
    have first := M.projected_kept sub h.1
    rw [M.rank_zero] at first
    have last := M.projected_kept sub h.2
    rw [M.last_rank h.2] at last
    exact and_congr first.symm last.symm
  exact ⟨fun h => ⟨M.trimmed_sub sub h,(iff (M.trimmed_sub sub h)).mp h⟩,
    fun h => (iff h.1).mpr h.2⟩

theorem project_eq (sub : Sub R S) (eq : M.profile S Z = M.profile S w) :
    M.profile R Z = M.profile R w := by
  rw [← M.profile_project sub Z,eq,M.profile_project sub]

theorem matches_of_profile (eq : M.profile (Join R T) Z = M.profile (Join R T) w)
    (matchesRef : M.Matches R T V w) : M.Matches R T V Z where
  base := (M.project_eq (sub_join R T) eq).trans matchesRef.base
  joint p hp := (M.project_eq (add_join R hp) eq).trans (matchesRef.joint p hp)

theorem timed_slot (lab : X → A) (z : List X) (sub : Sub R S)
    (h : M.Slot R (M.profile S (z.map lab)) j k) :
    (M.trace R lab z)[j]? = (M.trace S lab z)[k]? := by
  rw [← M.profile_map] at h
  have same := M.trace_value lab (M.trace S lab z) h.1
  rw [M.project sub,h.2] at same
  exact same

theorem timed_pair (lab : X → A) (z : List X) (sub : Sub R S)
    (h : M.Protected R (M.profile S (z.map lab)) j k) :
    (M.trace R lab z)[j]? = (M.trace S lab z)[k]? ∧
    (M.trace R lab z)[j+1]? = (M.trace S lab z)[k+1]? :=
  ⟨M.timed_slot lab z sub h.1,M.timed_slot lab z sub h.2⟩

/-- J indexes tested base gaps. The map pos locates them in a trace. -/
def Tests (J : Nat → Prop) (test : Nat → X → X → Prop) (pos : Nat → Nat) (z : List X) :=
  ∀ j, J j → ∃ x y, z[pos j]? = some x ∧ z[pos j+1]? = some y ∧ test j x y

def Survivor (R T : Family K) (V : List A) (lab : X → A) (J : Nat → Prop)
    (test : Nat → X → X → Prop) (z : List X) :=
  M.Trimmed R (z.map lab) ∧ M.Matches R T V (z.map lab) ∧ Tests J test id (M.trace R lab z)

variable {lab : X → A} {J : Nat → Prop} {test : Nat → X → X → Prop} {z z₀ : List X}

/-- In the part containing z₀, all membership tests are exactly
trimming, the enlarged descriptor word, and the relocated adjacent
tests. The relocated indices depend only on this word and the base. -/
theorem fixed_trace (ref : ∀ j, J j → ∃ i, M.Protected R V j i)
    (seed : M.Survivor R T V lab J test z₀) :
    ∃ pos : Nat → Nat,
      (∀ j, J j → M.Protected R (M.profile (Join R T) (z₀.map lab)) j (pos j)) ∧
      ∀ z, (M.Survivor R T V lab J test z ∧
          M.profile (Join R T) (z.map lab) = M.profile (Join R T) (z₀.map lab)) ↔
        (M.Trimmed (Join R T) (z.map lab) ∧
          M.profile (Join R T) (z.map lab) = M.profile (Join R T) (z₀.map lab) ∧
          Tests J test pos (M.trace (Join R T) lab z)) := by
  classical
  have existsPos (j : Nat) : ∃ k, J j →
      M.Protected R (M.profile (Join R T) (z₀.map lab)) j k := by
    by_cases h : J j
    · obtain ⟨i,pair⟩ := ref j h
      obtain ⟨k,good⟩ := M.adjacency seed.2.1 pair
      exact ⟨k,fun _ => good⟩
    exact ⟨0,fun j => False.elim (h j)⟩
  let pos := fun j => Classical.choose (existsPos j)
  have good (j) := Classical.choose_spec (existsPos j)
  refine ⟨pos,good,?_⟩
  intro z
  let S := Join R T
  have sub := sub_join R T
  have testing (e : M.profile S (z.map lab) = M.profile S (z₀.map lab)) :
      Tests J test id (M.trace R lab z) ↔ Tests J test pos (M.trace S lab z) := by
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    have pair : M.Protected R (M.profile S (z.map lab)) j (pos j) := by
      rw [e]; exact good j hj
    obtain ⟨left,right⟩ := M.timed_pair lab z sub pair
    simp only [id_eq,left,right,S]
  constructor
  · rintro ⟨⟨trim,_,tests⟩,eq⟩
    exact ⟨M.trimmed_sub sub trim,eq,(testing eq).mp tests⟩
  · rintro ⟨trim,eq,tests⟩
    have base := (M.trimmed_projection sub).mp seed.1
    have trim' := (M.trimmed_projection sub).mpr ⟨trim,by rw [eq]; exact base.2⟩
    exact ⟨⟨trim',M.matches_of_profile eq seed.2.1,(testing eq).mpr tests⟩,eq⟩

end GapCore.Probes

/-! ## GapCore.Weights -/

/-! Signed totals on a list of objects. Multiplicities are significant.
There is no sign hypothesis on weights and no distinctness assumption. -/

namespace GapCore

variable {X Y : Type} {xs : List X} {P Q : X → Prop} {w : X → Int}

noncomputable def select (xs : List X) (P : X → Prop) : List X := by
  classical
  exact xs.filter fun x => decide (P x)

noncomputable def score (xs : List X) (w : X → Int) (P : X → Prop) : Int := by
  classical
  exact (xs.map (fun x => if P x then w x else 0)).sum

@[simp] theorem select_mem {x : X} : x ∈ select xs P ↔ x ∈ xs ∧ P x := by
  classical
  simp [select]

theorem select_le (xs : List X) (P : X → Prop) : (select xs P).length ≤ xs.length :=
  List.length_filter_le _ _

theorem select_cons (x : X) (xs : List X) (P : X → Prop) [Decidable (P x)] :
    select (x::xs) P = if P x then x::select xs P else select xs P := by
  classical
  by_cases h : P x <;> simp [select,h]

theorem select_split (xs : List X) (P : X → Prop) :
    (select xs P).length + (select xs (fun x => ¬ P x)).length = xs.length := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [select_cons,select_cons]
    by_cases h : P x <;> simp [h] <;> omega

@[simp] theorem score_nil (w : X → Int) (P : X → Prop) : score [] w P = 0 := rfl

theorem score_cons (x : X) (xs : List X) (w : X → Int) (P : X → Prop) [Decidable (P x)] :
    score (x::xs) w P = (if P x then w x else 0) + score xs w P := by
  classical
  by_cases h : P x <;> simp [score,h]

theorem score_congr (w : X → Int) (h : ∀ x ∈ xs, P x ↔ Q x) :
    score xs w P = score xs w Q := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [score_cons,score_cons,ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      h x List.mem_cons_self]

theorem score_split (xs : List X) (w : X → Int) (P Q : X → Prop) :
    score xs w P = score xs w (fun x => P x ∧ Q x) + score xs w (fun x => P x ∧ ¬ Q x) := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [score_cons,score_cons,score_cons,ih]
    by_cases p : P x <;> by_cases q : Q x <;> simp [p,q] <;> omega

theorem score_select (xs : List X) (w : X → Int) (P Q : X → Prop) :
    score (select xs P) w Q = score xs w (fun x => P x ∧ Q x) := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [select_cons,score_cons]
    by_cases p : P x <;> simp [p,score_cons,ih]

theorem score_branch (xs : List X) (w : X → Int) (P Q : X → Prop) :
    score xs w Q = score (select xs P) w Q + score (select xs (fun x => ¬P x)) w Q := by
  rw [score_select,score_select,score_split xs w Q P]
  simp only [And.comm]

theorem score_witness (nonzero : score xs w P ≠ 0) : ∃ x ∈ xs, P x := by
  classical
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : P x
    · exact ⟨x,List.mem_cons_self,h⟩
    rw [score_cons,if_neg h,Int.zero_add] at nonzero
    obtain ⟨y,mem,ok⟩ := ih nonzero
    exact ⟨y,List.mem_cons_of_mem _ mem,ok⟩

/-- Some fibre of the partition has nonzero weight. -/
theorem nonzero_part (f : X → Y) (nz : score xs w P ≠ 0) :
    ∃ x ∈ xs, P x ∧ score xs w (fun y => P y ∧ f y = f x) ≠ 0 := by
  have aux (ys : List Y) (cover : ∀ x ∈ xs, P x → f x ∈ ys) :
      ∃ x ∈ xs, P x ∧ score xs w (fun y => P y ∧ f y = f x) ≠ 0 := by
    induction ys generalizing P with
    | nil =>
      obtain ⟨x,hx,p⟩ := score_witness nz
      exact False.elim (List.not_mem_nil (cover x hx p))
    | cons a ys ih =>
      by_cases good : score xs w (fun y => P y ∧ f y = a) ≠ 0
      · obtain ⟨x,hx,p,eq⟩ := score_witness good
        exact ⟨x,hx,p,by rw [eq]; exact good⟩
      have remain : score xs w (fun y => P y ∧ f y ≠ a) ≠ 0 := by
        intro e
        rw [score_split xs w P (fun y => f y = a),e] at nz
        exact good (by simpa using nz)
      obtain ⟨x,hx,⟨p,ne⟩,nonzero⟩ :=
        ih remain (fun x hx z => (List.mem_cons.mp (cover x hx z.1)).resolve_left z.2)
      refine ⟨x,hx,p,?_⟩
      rw [score_congr w (P := fun y => P y ∧ f y = f x)
        (Q := fun y => (P y ∧ f y ≠ a) ∧ f y = f x) (by
          intro y _
          exact ⟨fun h => ⟨⟨h.1,h.2.symm ▸ ne⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩)]
      exact nonzero
  exact aux (xs.map f) (fun x hx _ => List.mem_map.mpr ⟨x,hx,rfl⟩)

end GapCore

/-! ## GapCore.Sparse -/

/-! Choose a shortest conjunction with nonzero signed weight. For each
of its tests both branches inherit minimality on the remaining tests,
giving at least two to the power of the selected length many objects. -/

namespace GapCore

variable {X K : Type} {test : K → X → Prop} {xs : List X} {w : X → Int}
  {ts : List K} {Allowed : K → Prop}

def All (test : K → X → Prop) (ts : List K) (x : X) := ∀ t ∈ ts, test t x
def Permitted (Allowed : K → Prop) (ts : List K) := ∀ t ∈ ts, Allowed t

theorem all_cons (test : K → X → Prop) (t : K) (ts : List K) (x : X) :
    All test (t::ts) x ↔ test t x ∧ All test ts x := by simp [All]

theorem permit_cons {t : K} : Permitted Allowed (t::ts) ↔ Allowed t ∧ Permitted Allowed ts := by
  simp [Permitted]

theorem score_yes (xs : List X) (w : X → Int) (test : K → X → Prop) (t : K) (ts : List K) :
    score (select xs (test t)) w (All test ts) = score xs w (All test (t::ts)) := by
  rw [score_select]
  exact score_congr w (fun x _ => (all_cons test t ts x).symm)

structure Minimal (xs : List X) (w : X → Int) (test : K → X → Prop)
    (Allowed : K → Prop) (ts : List K) : Prop where
  good : Permitted Allowed ts
  nz : score xs w (All test ts) ≠ 0
  minimal : ∀ us, Permitted Allowed us → us.length < ts.length → score xs w (All test us) = 0

theorem minimal_size (h : Minimal xs w test Allowed ts) : 2^ts.length ≤ xs.length := by
  induction ts generalizing xs with
  | nil =>
    obtain ⟨x,hx,_⟩ := score_witness h.nz
    exact List.length_pos_of_mem hx
  | cons t ts ih =>
    obtain ⟨ok,allow⟩ := permit_cons.mp h.good
    have yes : Minimal (select xs (test t)) w test Allowed ts := by
      refine ⟨allow,by rw [score_yes]; exact h.nz,?_⟩
      intro us permit lt
      rw [score_yes]
      exact h.minimal _ (permit_cons.mpr ⟨ok,permit⟩) (by simpa)
    have no : Minimal (select xs (fun x => ¬ test t x)) w test Allowed ts := by
      refine ⟨allow,?_,?_⟩
      · intro zero
        have all := h.minimal ts allow (Nat.lt_succ_self _)
        rw [score_branch xs w (test t),zero,Int.add_zero] at all
        exact yes.nz all
      · intro us permit lt
        have all := h.minimal us permit (by simp; omega)
        rw [score_branch xs w (test t),yes.minimal us permit lt,Int.zero_add] at all
        exact all
    have a := ih yes
    have b := ih no
    rw [List.length_cons,Nat.pow_succ,← select_split xs (test t)]
    omega

/-- All tests are positive requirements, even if a smaller branch
corresponds to a negative answer. No logarithm rounding is needed. -/
theorem sparse_selection (allow : Permitted Allowed ts) (nz : score xs w (All test ts) ≠ 0) :
    ∃ us, Permitted Allowed us ∧ 2^us.length ≤ xs.length ∧ score xs w (All test us) ≠ 0 := by
  have aux (n : Nat) (eq : ts.length = n) : ∃ us, Minimal xs w test Allowed us := by
    induction n using Nat.strongRecOn generalizing ts with
    | ind n ih =>
      by_cases existsSmall : ∃ us, Permitted Allowed us ∧ us.length < n ∧ score xs w (All test us) ≠ 0
      · obtain ⟨us,p,lt,yes⟩ := existsSmall
        exact ih us.length lt p yes rfl
      refine ⟨ts,allow,nz,?_⟩
      intro us p lt
      exact Classical.byContradiction fun no => existsSmall ⟨us,p,by omega,no⟩
  obtain ⟨us,m⟩ := aux ts.length rfl
  exact ⟨us,m.good,minimal_size m,m.nz⟩

/-- A direct form in which selection is restricted to tests from ts. -/
theorem sparse_subfamily (nz : score xs w (All test ts) ≠ 0) :
    ∃ us, (∀ t ∈ us, t ∈ ts) ∧ 2^us.length ≤ xs.length ∧ score xs w (All test us) ≠ 0 :=
  sparse_selection (Allowed := fun t => t ∈ ts) (fun _ m => m) nz

end GapCore

/-! ## GapCore.Selection -/

/-! Sparse selection in Section 6. The objects can carry their source
stream and sign even when their full report sequences are identical. -/

namespace GapCore

theorem finite_choices {O K : Type} (xs : List O) (need : O → Prop) (ok : K → Prop)
    (works : K → O → Prop) (existsChoice : ∀ x ∈ xs, need x → ∃ p, ok p ∧ works p x) :
    ∃ ps, Permitted ok ps ∧ ∀ x ∈ xs, need x → ∃ p ∈ ps, works p x := by
  induction xs with
  | nil => exact ⟨[],by simp [Permitted]⟩
  | cons x xs ih =>
    obtain ⟨ps,pass,haveIt⟩ := ih (fun y hy => existsChoice y (List.mem_cons_of_mem _ hy))
    by_cases h : need x
    · obtain ⟨p,hp,e⟩ := existsChoice x List.mem_cons_self h
      refine ⟨p::ps,permit_cons.mpr ⟨hp,pass⟩,?_⟩
      intro y hy n
      rcases List.mem_cons.mp hy with rfl|m
      · exact ⟨p,List.mem_cons_self,e⟩
      obtain ⟨q,hq,e⟩ := haveIt y m n
      exact ⟨q,List.mem_cons_of_mem _ hq,e⟩
    refine ⟨ps,pass,?_⟩
    intro y hy n
    exact haveIt _ ((List.mem_cons.mp hy).resolve_left (by rintro rfl; contradiction)) n

namespace Probes

variable {A K Q X O : Type} (M : Probes A K Q) {R T : Family K} {V Z : List A}
  {xs : List O} {w : O → Int} {data : O → List A} {ok : K → Prop}

def Separates (p : K) (V Z : List A) := M.read M.init V p ≠ M.read M.init Z p

theorem equal_output (p : K) (mem : R p) (e : M.profile R Z = M.profile R V) :
    M.read M.init V p = M.read M.init Z p := by
  have sub : Sub R R := fun _ h => h
  have z := M.final_agree sub Z p mem
  rw [e] at z
  exact (M.final_agree sub V p mem).trans z.symm

def Joint (R : Family K) (V : List A) (data : O → List A) (p : K) (x : O) :=
  M.profile (AddOne R p) (data x) = M.profile (AddOne R p) V

theorem sparse_joint (R : Family K)
    (dist : ∀ x ∈ xs, data x ≠ V → ∃ p, ok p ∧ M.Separates p V (data x))
    (nz : score xs w (fun x => data x = V) ≠ 0) :
    ∃ ps : List K, Permitted ok ps ∧ 2^ps.length ≤ xs.length ∧
      score xs w (All (M.Joint R V data) ps) ≠ 0 := by
  obtain ⟨ts,permit,all⟩ := finite_choices xs (fun x => data x ≠ V) ok
    (fun p x => M.Separates p V (data x)) dist
  apply sparse_selection permit
  rw [score_congr w (Q := fun x => data x = V) (by
    intro x hx
    constructor
    · intro pass
      apply Classical.byContradiction
      intro ne
      obtain ⟨p,hp,sep⟩ := all x hx ne
      exact sep (M.equal_output (R := AddOne R p) p (.inr rfl) (pass p hp))
    · intro eq p _
      unfold Joint
      rw [eq])]
  exact nz

def Eligible (R : Family K) (V : List A) (lab : X → A) (J : Nat → Prop)
    (test : Nat → X → X → Prop) (z : List X) :=
  M.Trimmed R (z.map lab) ∧ M.profile R (z.map lab) = M.profile R V ∧
    Tests J test id (M.trace R lab z)

def listed (ps : List K) : Family K := fun p => p ∈ ps

variable {reports : O → List X} {lab : X → A} {J : Nat → Prop} {test : Nat → X → X → Prop}

theorem survivor_selection
    (dist : ∀ x ∈ xs, M.Eligible R V lab J test (reports x) → (reports x).map lab ≠ V →
      ∃ p, ok p ∧ M.Separates p V ((reports x).map lab))
    (nz : score xs w (fun x => M.Eligible R V lab J test (reports x) ∧
      (reports x).map lab = V) ≠ 0) :
    ∃ ps : List K, Permitted ok ps ∧ 2^ps.length ≤ xs.length ∧
      score xs w (fun x => M.Survivor R (listed ps) V lab J test (reports x)) ≠ 0 := by
  let E (x) := M.Eligible R V lab J test (reports x)
  let d (x) := (reports x).map lab
  have has (x) (hx : x ∈ select xs E) := dist x (select_mem.mp hx).1 (select_mem.mp hx).2
  have good : score (select xs E) w (fun x => d x = V) ≠ 0 := by rw [score_select]; exact nz
  obtain ⟨ps,permit,small,signed⟩ := M.sparse_joint R (data := d) has good
  refine ⟨ps,permit,Nat.le_trans small (select_le _ _),?_⟩
  rw [score_select] at signed
  intro zero
  apply signed
  rw [← zero]
  apply score_congr
  intro o _
  exact ⟨fun h => ⟨h.1.1,⟨h.1.2.1,h.2⟩,h.1.2.2⟩,
    fun h => ⟨⟨h.1,h.2.1.base,h.2.2⟩,h.2.1.joint⟩⟩

end Probes
end GapCore

/-! ## GapCore.Compression -/

/-! Two uses of sparse selection and the final nonzero trace class.
The reports retain their original payloads throughout. -/

namespace GapCore.Probes

variable {A K Q X O : Type} {V : List A} {xs : List O} {w : O → Int}
  {reports : O → List X} {lab : X → A} {J : Nat → Prop} {test : Nat → X → X → Prop}
  {R T : Family K} {ok : K → Prop} {before : Nat → Nat}

/-- First selection, restricted to objects spelling V. Only actual
slot tests in js may be used. -/
theorem sparse_gaps {js : List Nat}
    (nz : score xs w (fun x => (reports x).map lab = V ∧
      Tests (listed js) test id (reports x)) ≠ 0) :
    ∃ us : List Nat, (∀ j ∈ us, j ∈ js) ∧ 2^us.length ≤ xs.length ∧
      score xs w (fun x => (reports x).map lab = V ∧
        Tests (listed us) test id (reports x)) ≠ 0 := by
  let spell := fun x => (reports x).map lab = V
  let gap (j : Nat) (o : O) := ∃ x y, (reports o)[j]? = some x ∧
    (reports o)[j+1]? = some y ∧ test j x y
  have good : score (select xs spell) w (All gap js) ≠ 0 := by
    rw [score_select]
    exact nz
  obtain ⟨us,sub,small,signed⟩ := sparse_subfamily good
  rw [score_select] at signed
  exact ⟨us,sub,Nat.le_trans small (select_le _ _),signed⟩

variable (M : Probes A K Q)

theorem base_tests {z : List X} (spell : z.map lab = V)
    (ref : ∀ j, J j → M.Protected R V j (before j)) :
    Tests J test before z ↔ Tests J test id (M.trace R lab z) := by
  subst V
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  obtain ⟨⟨a,ja⟩,b,jb⟩ := ref j hj
  have left := M.trace_value lab z a
  have right := M.trace_value lab z b
  rw [ja] at left
  rw [jb] at right
  simp only [id_eq,left,right]

theorem eligible_score (trim : M.Trimmed R V)
    (ref : ∀ j, J j → M.Protected R V j (before j)) :
    score xs w (fun o => (reports o).map lab = V ∧ Tests J test before (reports o)) =
      score xs w (fun o => M.Eligible R V lab J test (reports o) ∧ (reports o).map lab = V) := by
  apply score_congr
  intro o _
  constructor
  · rintro ⟨e,tests⟩
    exact ⟨⟨by rwa [e],by rw [e],(M.base_tests e ref).mp tests⟩,e⟩
  · rintro ⟨eligible,e⟩
    exact ⟨e,(M.base_tests e ref).mpr eligible.2.2⟩

/-- After the first selection, j is the rank in the base trace and
before j is its location in the original descriptor word V. -/
theorem compression (trim : M.Trimmed R V)
    (ref : ∀ j, J j → M.Protected R V j (before j))
    (dist : ∀ o ∈ xs, M.Eligible R V lab J test (reports o) → (reports o).map lab ≠ V →
      ∃ p, ok p ∧ M.Separates p V ((reports o).map lab))
    (nz : score xs w (fun o => (reports o).map lab = V ∧ Tests J test before (reports o)) ≠ 0) :
    ∃ (ps : List K) (U : List A) (pos : Nat → Nat),
      Permitted ok ps ∧ 2^ps.length ≤ xs.length ∧
      M.Matches R (listed ps) V U ∧ M.Trimmed (Join R (listed ps)) U ∧
      M.profile (Join R (listed ps)) U = U ∧
      (∀ j, J j → M.Protected R U j (pos j)) ∧
      score xs w (fun o => M.Trimmed (Join R (listed ps)) ((reports o).map lab) ∧
        M.profile (Join R (listed ps)) ((reports o).map lab) = U ∧
        Tests J test pos (M.trace (Join R (listed ps)) lab (reports o))) ≠ 0 := by
  rw [M.eligible_score trim ref] at nz
  obtain ⟨ps,permit,small,signed⟩ := M.survivor_selection dist nz
  let S := Join R (listed ps)
  let f (o : O) := M.profile S ((reports o).map lab)
  obtain ⟨o,_,seed,part⟩ := nonzero_part f signed
  obtain ⟨pos,good,iff⟩ := M.fixed_trace (fun j hj => ⟨before j,ref j hj⟩) seed
  have reflSub : Sub S S := fun _ h => h
  have idempotent : M.profile S (f o) = f o := M.profile_project reflSub _
  have enlarged := M.trimmed_sub (sub_join R (listed ps)) seed.1
  refine ⟨ps,f o,pos,permit,small,M.matches_of_profile idempotent seed.2.1,
    ((M.trimmed_projection reflSub).mp enlarged).2,idempotent,good,?_⟩
  intro zero
  apply part
  rw [← zero]
  exact score_congr w (fun x _ => iff (reports x))

end GapCore.Probes

/-! ## GapCore.Budget -/

/-! The reference bounds for each probe transfer to a single enlarged
trace class. Duplicate entries in the lists only overcount the budget. -/

namespace GapCore.Probes

variable {A K Q : Type} {ps rs : List K} {U V : List A} {b : Nat}

private theorem total_lt {f g : K → Nat} (weak : ∀ p ∈ ps, f p ≤ g p)
    (strict : ∃ p ∈ ps, f p < g p) : total ps f < total ps g := by
  induction ps with
  | nil => simp at strict
  | cons p ps ih =>
    rw [total_cons,total_cons]
    have tail (q) (m : q ∈ ps) := weak q (List.mem_cons_of_mem _ m)
    have earlier := weak p List.mem_cons_self
    obtain ⟨q,hq,lt⟩ := strict
    rcases List.mem_cons.mp hq with rfl|mem
    · have := total_le tail
      omega
    have := ih tail ⟨q,mem,lt⟩
    omega

variable (M : Probes A K Q)

def Progress (ps : List K) (mass : K → Q → Nat) :=
  ∀ p ∈ ps, ∀ a q, M.step p a q ≠ q → mass p q < mass p (M.step p a q)

def energy (ps : List K) (mass : K → Q → Nat) (s : K → Q) :=
  total ps (fun p => mass p (s p))

theorem length_energy {mass : K → Q → Nat} (prog : M.Progress ps mass)
    (s : K → Q) (w : List A) :
    (M.traceFrom (listed ps) id s w).length + energy ps mass s ≤
      energy ps mass (M.read s w) := by
  classical
  induction w generalizing s with
  | nil => simp [read]
  | cons a w ih =>
    have step (p) (hp : p ∈ ps) : mass p (s p) ≤ mass p (M.next s a p) := by
      by_cases eq : M.next s a p = s p
      · rw [eq]; exact Nat.le_refl _
      exact Nat.le_of_lt (prog p hp _ _ eq)
    have tail := ih (M.next s a)
    rw [from_cons,id_eq,read]
    split
    · next ch =>
        obtain ⟨p,hp,e⟩ := ch
        have inc : energy ps mass s < energy ps mass (M.next s a) :=
          total_lt step ⟨p,hp,prog p hp a _ e⟩
        rw [List.length_cons]
        omega
    · have weak : energy ps mass s ≤ energy ps mass (M.next s a) := total_le step
      omega

theorem combined (rs ps : List K) : Join (listed rs) (listed ps) = listed (rs++ps) := by
  funext p
  apply propext
  exact List.mem_append.symm

theorem class_output (h : M.Matches (listed rs) (listed ps) V U)
    (p : K) (mem : p ∈ rs++ps) :
    M.read M.init V p = M.read M.init U p := by
  rcases List.mem_append.mp mem with base|extra
  · exact M.equal_output p base h.base
  exact M.equal_output p (.inr rfl) (h.joint p extra)

theorem compressed_length {mass : K → Q → Nat}
    (h : M.Matches (listed rs) (listed ps) V U)
    (fixed : M.profile (Join (listed rs) (listed ps)) U = U)
    (prog : M.Progress (rs++ps) mass)
    (budget : ∀ p ∈ rs++ps, mass p (M.read M.init V p) ≤ b) :
    U.length ≤ (rs.length + ps.length)*b := by
  rw [combined] at fixed
  have length := M.length_energy prog M.init U
  change (M.profile (listed (rs++ps)) U).length + _ ≤ _ at length
  rw [fixed] at length
  apply Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) length)
  rw [← List.length_append,← total_const]
  apply total_le
  intro p hp
  rw [← M.class_output h p hp]
  exact budget p hp

def Named (ps : List K) (names : K → List A) :=
  ∀ p ∈ ps, ∀ a q, M.step p a q ≠ q → a ∈ names p

theorem from_named {names : K → List A} (valid : M.Named ps names)
    (s : K → Q) (w : List A) (a : A) (h : a ∈ M.traceFrom (listed ps) id s w) :
    a ∈ ps.flatMap names := by
  classical
  induction w generalizing s with
  | nil => simp at h
  | cons x w ih =>
    rw [from_cons,id_eq] at h
    split at h
    · next ch =>
        rcases List.mem_cons.mp h with e|tail
        · subst a
          obtain ⟨p,hp,changed⟩ := ch
          exact List.mem_flatMap.mpr ⟨p,hp,valid p hp x _ changed⟩
        exact ih _ tail
    exact ih _ h

theorem alphabet_bound {names : K → List A}
    (fixed : M.profile (Join (listed rs) (listed ps)) U = U)
    (valid : M.Named (rs++ps) names)
    (size : ∀ p ∈ rs++ps, (names p).length ≤ b) :
    ∃ alphabet : List A, alphabet.length ≤ (rs.length+ps.length)*b ∧
      ∀ a ∈ U, a ∈ alphabet := by
  have aux (ts : List K) (le : ∀ p ∈ ts, (names p).length ≤ b) :
      (ts.flatMap names).length ≤ ts.length*b := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add (ih (fun u hu => le u (List.mem_cons_of_mem _ hu))) (le _ List.mem_cons_self)
  rw [combined] at fixed
  refine ⟨(rs++ps).flatMap names,by rw [← List.length_append]; exact aux _ size,?_⟩
  intro a ha
  exact M.from_named valid M.init U a (show a ∈ M.profile (listed (rs++ps)) U by rwa [fixed])

end GapCore.Probes

/-! ## GapCore.Reindex -/

/-! Move the first selected gaps from original slot numbers to base
ranks, then to positions in the final trace. All ranks are zero based. -/

namespace GapCore.Probes

variable {A K Q X O : Type} (M : Probes A K Q) {V : List A} {J : Nat → Prop}
  {R : Family K} {test : Nat → X → X → Prop}

def Guarded (R : Family K) (V : List A) (J : Nat → Prop) :=
  ∀ i, J i → M.Kept R V i ∧ M.Kept R V (i+1)

def ranks (R : Family K) (V : List A) (J : Nat → Prop) (j : Nat) :=
  ∃ i, J i ∧ M.rank R V i = j

theorem reindex (h : M.Guarded R V J) :
    ∃ src : Nat → Nat,
      (∀ j, M.ranks R V J j → J (src j) ∧ M.Protected R V j (src j)) ∧
      ∀ i, J i → src (M.rank R V i) = i := by
  classical
  have aux (j : Nat) : ∃ i, M.ranks R V J j → J i ∧ M.Protected R V j i := by
    by_cases active : M.ranks R V J j
    · obtain ⟨i,hi,rfl⟩ := active
      exact ⟨i,fun _ => ⟨hi,M.original_pair (h i hi).1 (h i hi).2⟩⟩
    exact ⟨0,fun hj => False.elim (active hj)⟩
  let src (j : Nat) := Classical.choose (aux j)
  have pick (j : Nat) := Classical.choose_spec (aux j)
  refine ⟨src,pick,?_⟩
  intro i hi
  exact M.slot_unique (pick _ ⟨i,hi,rfl⟩).2.1 ⟨(h i hi).1,rfl⟩

theorem tests_reindex {src : Nat → Nat}
    (pick : ∀ j, M.ranks R V J j → J (src j) ∧ M.Protected R V j (src j))
    (inverse : ∀ i, J i → src (M.rank R V i) = i) (test : Nat → X → X → Prop)
    (pos : Nat → Nat) (z : List X) :
    Tests (M.ranks R V J) (fun j => test (src j)) pos z ↔
      Tests J test (fun i => pos (M.rank R V i)) z := by
  constructor
  · intro pass i hi
    have e := pass (M.rank R V i) ⟨i,hi,rfl⟩
    simpa only [inverse i hi] using e
  · intro pass j hj
    have e := pass (src j) (pick j hj).1
    simpa only [(pick j hj).2.1.2] using e

variable {xs : List O} {w : O → Int} {reports : O → List X}
  {lab : X → A} {ok : K → Prop}

/-- Input and output use the very same tests indexed by the original i.
The conclusion includes the updated location of each protected gap. -/
theorem raw_compression (trim : M.Trimmed R V) (guarded : M.Guarded R V J)
    (dist : ∀ o ∈ xs, (reports o).map lab ≠ V → ∃ p, ok p ∧ M.Separates p V ((reports o).map lab))
    (nz : score xs w (fun o => (reports o).map lab = V ∧ Tests J test id (reports o)) ≠ 0) :
    ∃ (ps : List K) (U : List A) (new : Nat → Nat),
      Permitted ok ps ∧ 2^ps.length ≤ xs.length ∧
      M.Matches R (listed ps) V U ∧ M.profile (Join R (listed ps)) U = U ∧
      (∀ i, J i → M.Protected R U (M.rank R V i) (new i)) ∧
      score xs w (fun o => M.Trimmed (Join R (listed ps)) ((reports o).map lab) ∧
        M.profile (Join R (listed ps)) ((reports o).map lab) = U ∧
        Tests J test new (M.trace (Join R (listed ps)) lab (reports o))) ≠ 0 := by
  obtain ⟨src,pick,inverse⟩ := M.reindex guarded
  have init : score xs w (fun o => (reports o).map lab = V ∧
      Tests (M.ranks R V J) (fun j => test (src j)) src (reports o)) ≠ 0 := by
    have iff (o : O) : Tests (M.ranks R V J) (fun j => test (src j)) src (reports o) ↔
        Tests J test id (reports o) := by
      rw [M.tests_reindex pick inverse test src]
      apply forall_congr'
      intro i
      apply forall_congr'
      intro hi
      simp only [inverse i hi,id_eq]
    simpa only [iff] using nz
  obtain ⟨ps,U,pos,permit,small,matchAll,_,fixed,protect,good⟩ :=
    M.compression trim (fun j hj => (pick j hj).2) (fun o ho _ => dist o ho) init
  refine ⟨ps,U,fun i => pos (M.rank R V i),permit,small,matchAll,fixed,
    fun i hi => protect _ ⟨i,hi,rfl⟩,?_⟩
  simpa only [M.tests_reindex pick inverse test pos] using good

end GapCore.Probes

/-! ## GapCore.Base -/

/-! Distinguishing the result of deleting a single slot forces a probe
that changes at that slot. One such probe per required position suffices. -/

namespace GapCore.Probes

variable {A K Q : Type} (M : Probes A K Q) {V : List A} {ok : K → Prop}
  {p : K} {i : Nat}

def Distinguishable (ok : K → Prop) (V : List A) :=
  ∀ Z, Z ≠ V → ∃ p, ok p ∧ M.Separates p V Z

theorem read_append (s : K → Q) (v w : List A) :
    M.read s (v++w) = M.read (M.read s v) w := by
  induction v generalizing s with
  | nil => rfl
  | cons a v ih => exact ih _

theorem independent (s t : K → Q) (w : List A) (eq : s p = t p) :
    M.read s w p = M.read t w p := by
  induction w generalizing s t with
  | nil => exact eq
  | cons a w ih => exact ih _ _ (congrArg (M.step p a) eq)

theorem deletion (dist : M.Distinguishable ok V) (lt : i < V.length) :
    ∃ p, ok p ∧ M.Kept (fun q => q = p) V i := by
  let Z := V.take i ++ V.drop (i+1)
  have short : Z ≠ V := by
    have le : Z.length < V.length := by
      unfold Z
      rw [List.length_append,List.length_take,List.length_drop]
      omega
    exact fun eq => Nat.ne_of_lt le (congrArg List.length eq)
  obtain ⟨p,hp,diff⟩ := dist Z short
  refine ⟨p,hp,V[i],List.getElem?_eq_getElem lt,p,rfl,?_⟩
  intro unchanged
  apply diff
  have eq := List.take_append_drop i V
  rw [List.drop_eq_getElem_cons lt] at eq
  unfold Z
  rw [M.read_append,← eq]
  have rewriteLeft : M.read M.init (V.take i ++ V[i] :: V.drop (i+1)) p =
      M.read (M.read M.init (V.take i)) (V.drop (i+1)) p := by
    rw [M.read_append,read]
    exact M.independent _ _ _ unchanged
  rw [rewriteLeft,eq]

def needed (V : List A) (js : List Nat) :=
  [0,V.length-1] ++ js ++ js.map (fun j => j+1)

theorem base_exists {js : List Nat} (nonempty : 0 < V.length)
    (valid : ∀ i ∈ js, i+1 < V.length) (dist : M.Distinguishable ok V) :
    ∃ rs : List K, Permitted ok rs ∧ rs.length = 2+2*js.length ∧
      M.Trimmed (listed rs) V ∧ M.Guarded (listed rs) V (listed js) := by
  have pick (i : Nat) : ∃ p, ok p ∧ (i < V.length → M.Kept (fun q => q = p) V i) := by
    by_cases h : i < V.length
    · obtain ⟨p,hp,mark⟩ := M.deletion dist h
      exact ⟨p,hp,fun _ => mark⟩
    obtain ⟨p,hp,_⟩ := M.deletion dist nonempty
    exact ⟨p,hp,fun lt => False.elim (h lt)⟩
  let f (i) := Classical.choose (pick i)
  let rs := (needed V js).map f
  have all (i) := Classical.choose_spec (pick i)
  have keep (i) (m : i ∈ needed V js) (lt : i < V.length) : M.Kept (listed rs) V i := by
    have mem : f i ∈ rs := List.mem_map.mpr ⟨i,m,rfl⟩
    have sub : Sub (fun q => q = f i) (listed rs) := by
      intro q e
      exact e.symm ▸ mem
    exact M.kept_sub sub ((all i).2 lt)
  refine ⟨rs,?_,?_,⟨keep 0 (by simp [needed]) nonempty,
    keep _ (by simp [needed]) (by omega)⟩,?_⟩
  · intro p mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    exact (all j).1
  · simp [rs,needed]; omega
  · intro i hi
    have lt := valid i hi
    exact ⟨keep i (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hi)))) (by omega),
      keep _ (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,hi,rfl⟩))) lt⟩

end GapCore.Probes

/-! ## GapCore.SectionSix -/

/-! The finite compression conclusion from the Section 5 probe hypothesis
and a nonzero signed class of passing reference copies. -/

namespace GapCore.Probes

variable {A K Q X O : Type} (M : Probes A K Q) {V : List A} {js : List Nat}
  {xs : List O} {w : O → Int} {reports : O → List X}
  {lab : X → A} {test : Nat → X → X → Prop} {ok : K → Prop}

theorem section_six (nonempty : 0 < V.length) (valid : ∀ i ∈ js, i+1 < V.length)
    (dist : M.Distinguishable ok V)
    (nz : score xs w (fun o => (reports o).map lab = V ∧ Tests (listed js) test id (reports o)) ≠ 0) :
    ∃ (us : List Nat) (rs ps : List K) (U : List A) (new : Nat → Nat),
      (∀ i ∈ us, i ∈ js) ∧ 2^us.length ≤ xs.length ∧
      rs.length = 2+2*us.length ∧ 2^ps.length ≤ xs.length ∧
      Permitted ok (rs++ps) ∧ M.Matches (listed rs) (listed ps) V U ∧
      M.profile (Join (listed rs) (listed ps)) U = U ∧
      (∀ i ∈ us, M.Protected (listed rs) U (M.rank (listed rs) V i) (new i)) ∧
      (∀ i ∈ us, ∀ j ∈ us, i < j → new i < new j) ∧
      score xs w (fun o =>
        M.Trimmed (Join (listed rs) (listed ps)) ((reports o).map lab) ∧
        M.profile (Join (listed rs) (listed ps)) ((reports o).map lab) = U ∧
        Tests (listed us) test new (M.trace (Join (listed rs) (listed ps)) lab (reports o))) ≠ 0 := by
  obtain ⟨us,sub,bound,signed⟩ := sparse_gaps nz
  obtain ⟨rs,allowed,len,trim,base⟩ := M.base_exists (js := us) nonempty
    (fun i hi => valid i (sub i hi)) dist
  obtain ⟨ps,U,new,permit,small,matchAll,fixed,protect,good⟩ :=
    M.raw_compression trim base (fun o _ => dist ((reports o).map lab)) signed
  refine ⟨us,rs,ps,U,new,sub,bound,len,small,?_,matchAll,fixed,protect,?_,good⟩
  · intro p hp
    exact (List.mem_append.mp hp).elim (allowed p) (permit p)
  · intro i hi j hj lt
    have order := M.rank_strict (base i hi).1 lt
    apply Nat.lt_of_not_ge
    intro reverse
    have comp := M.rank_mono (listed rs) U reverse
    rw [(protect j hj).1.2,(protect i hi).1.2] at comp
    exact Nat.not_le_of_lt order comp

/-- At most two endpoint probes and three probes per bit of object
count, including the second round. -/
theorem size_budget {r a b n e : Nat} (base : r = 2 + 2*a) (first : 2^a ≤ n)
    (second : 2^b ≤ n) (cap : n < 2^e) : r+b ≤ 2+3*e := by
  have ha : a < e := Nat.lt_of_not_ge (fun ge =>
    Nat.not_le_of_lt cap (Nat.le_trans (Nat.pow_le_pow_right (by decide) ge) first))
  have hb : b < e := Nat.lt_of_not_ge (fun ge =>
    Nat.not_le_of_lt cap (Nat.le_trans (Nat.pow_le_pow_right (by decide) ge) second))
  omega

end GapCore.Probes

/-! ## GapCore.Overlap -/

/-! Last-gap Section 3. Gap slots here start at zero. Separately chosen
tests can mix all values except for the two distinguished last gaps. -/

namespace GapCore.Overlap

abbrev Test := Nat → Nat → Prop
abbrev Values := Nat → Nat

def Guard (g : Values) (m A B : Nat) (test : Test) :=
  ∀ j, j < m → ∀ x, (x = A ∨ x = B) → test j x → g j = x

def Pass (g : Values) (m shift : Nat) (test : Test) :=
  ∀ j, j < m → test j (g (shift+j))

variable {g f : Values} {L m h u v : Nat} {left right : Test}

theorem swap_guard {A B : Nat} (ok : Guard g m A B left) : Guard g m B A left :=
  fun i hi x e => ok i hi x e.symm

/-- L is the index of the last gap, so m = L+1. The contradiction
requires only that the sum of the two shifts be at most L. -/
theorem incompatible (same : ∀ j, j < L → g j = f j) (diff : g L ≠ f L)
    (testL : Guard g (L+1) (g L) (f L) left)
    (testR : Guard f (L+1) (g L) (f L) right)
    (pos : 0 < u) (pos' : 0 < v) (fit : u+v ≤ L)
    (first : Pass g (L+1) u left) (second : Pass f (L+1) v right) : False := by
  have hitL := first (L-u) (by omega)
  rw [show u+(L-u) = L by omega] at hitL
  have backL := testL (L-u) (by omega) _ (.inl rfl) hitL
  have hitR := second (L-v) (by omega)
  rw [show v+(L-v) = L by omega] at hitR
  have backR := testR (L-v) (by omega) _ (.inr rfl) hitR
  let j := L-u-v
  have small : j < L := by unfold j; omega
  have crossL := first j (by omega)
  rw [show u+j = L-v by unfold j; omega,same (L-v) (by omega),backR] at crossL
  have crossR := second j (by omega)
  rw [show v+j = L-u by unfold j; omega,← same (L-u) (by omega),backL] at crossR
  have x := testL j (by omega) _ (.inr rfl) crossL
  have y := testR j (by omega) _ (.inl rfl) crossR
  exact diff (y.symm.trans ((same j small).symm.trans x))

/-- The two periodicity tests need not use the same moduli. -/
def modulo (g moduli : Values) : Test := fun j x => x % moduli j = g j % moduli j

def Distinguishes (g moduli : Values) (m A B : Nat) :=
  ∀ j, j < m → ∀ x, (x = A ∨ x = B) → x ≠ g j → x % moduli j ≠ g j % moduli j

theorem guard_modulo {A B : Nat} {q : Values} (ok : Distinguishes g q m A B) :
    Guard g m A B (modulo g q) := by
  intro j hj x exceptional pass
  exact Classical.byContradiction fun ne => ok j hj x exceptional (Ne.symm ne) pass

/-- On a finite stream with last report number N, only times 0 through
N are inspected. The first report is the unique special report. -/
structure Stream (N k : Nat) where
  time : Values
  zero : time 0 = 0
  spacing : ∀ i, i < N → time i + k ≤ time (i+1)

variable {N k s z : Nat} {X Y : Stream N k}

def window (X : Stream N k) (s : Nat) : Values :=
  fun j => X.time (s+j+1) - X.time (s+j)

def Passing (X : Stream N k) (s m : Nat) (test : Test) (z : Nat) :=
  z+m ≤ N ∧ (z = 0 ↔ s = 0) ∧ ∀ j, j < m → test j (window X z j)

def Clear (X : Stream N k) (s m h : Nat) (test : Test) :=
  ∀ z, Passing X s m test z → X.time s < X.time z → X.time s + k*h ≤ X.time z

theorem spaced (X : Stream N k) (le : s ≤ z) (endPt : z ≤ N) :
    X.time s + k*(z-s) ≤ X.time z := by
  induction le with
  | refl => simp
  | @step z le ih =>
    have step := X.spacing z endPt
    have old := ih (Nat.le_of_lt endPt)
    rw [Nat.succ_sub le,Nat.mul_succ,← Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_right old _) step

theorem strict (X : Stream N k) (pk : 0 < k) (lt : s < z) (endPt : z ≤ N) :
    X.time s < X.time z := by
  have := spaced X (Nat.le_of_lt lt) endPt
  have := Nat.mul_pos pk (Nat.sub_pos_of_lt lt)
  omega

theorem later {test : Test} (base : s+m ≤ N) (hn : ¬ Clear X s m h test) :
    s ≠ 0 ∧ ∃ u, 0 < u ∧ u < h ∧ Pass (window X s) m u test := by
  have bad : ∃ z, Passing X s m test z ∧ X.time s < X.time z ∧ X.time z < X.time s+k*h := by
    apply Classical.byContradiction
    intro no
    apply hn
    intro z pass lt
    exact Nat.le_of_not_gt fun e => no ⟨z,pass,lt,e⟩
  obtain ⟨z,⟨endPt,special,pass⟩,after,near⟩ := bad
  have advance : s < z := by
    apply Nat.lt_of_not_ge
    intro ge
    have := spaced X ge (by omega)
    omega
  have small : z-s < h := by
    apply Nat.lt_of_not_ge
    intro ge
    have := spaced X (Nat.le_of_lt advance) (by omega)
    have := Nat.mul_le_mul_left k ge
    omega
  refine ⟨fun e => Nat.ne_of_gt (show 0 < z by omega) (special.mpr e),z-s,
    by omega,small,?_⟩
  intro j hj
  unfold window
  rw [show s + (z-s+j) = z+j by omega]
  exact pass j hj

/-- The start type restriction handles every short initial window.
At a real start the last slot is at least 2h−2. -/
theorem one_sided (base : s+(L+1) ≤ N) (full : s ≠ 0 → 2*h ≤ L+2)
    (same : ∀ j, j < L → window X s j = window Y s j)
    (diff : window X s L ≠ window Y s L)
    (testL : Guard (window X s) (L+1) (window X s L) (window Y s L) left)
    (testR : Guard (window Y s) (L+1) (window X s L) (window Y s L) right) :
    Clear X s (L+1) h left ∨ Clear Y s (L+1) h right := by
  by_cases a : Clear X s (L+1) h left
  · exact .inl a
  right
  apply Classical.byContradiction
  intro b
  obtain ⟨real,u,hu,su,p⟩ := later base a
  obtain ⟨_,v,hv,sv,q⟩ := later base b
  have := full real
  exact incompatible same diff testL testR hu hv (by omega) p q

end GapCore.Overlap

/-! ## GapCore.FirstDifference -/

/-! Recover the exact v2 window from the first unequal timestamp. -/

namespace GapCore.Overlap

variable {N k h i s m L z : Nat} {X Y : Stream N k} {left right : Test}

structure First (X Y : Stream N k) (i : Nat) : Prop where
  bound : i ≤ N
  earlier : ∀ j, j < i → X.time j = Y.time j
  differs : X.time i ≠ Y.time i

theorem First.symm (e : First X Y i) : First Y X i :=
  ⟨e.bound,fun j h => (e.earlier j h).symm,Ne.symm e.differs⟩

theorem First.positive (e : First X Y i) : 0 < i := by
  cases i with
  | zero => exact False.elim (e.differs (X.zero.trans Y.zero.symm))
  | succ i => omega

def width (i h : Nat) := min i (2*h-1)
def start (i h : Nat) := i - width i h
def last (i h : Nat) := width i h - 1
def finalGap (X : Stream N k) (i h : Nat) := window X (start i h) (last i h)

theorem geometry (e : First X Y i) (ph : 0 < h) :
    width i h = last i h + 1 ∧ start i h + width i h = i ∧
    (start i h ≠ 0 → 2*h ≤ last i h + 2) := by
  have := e.positive
  unfold last start width
  omega

theorem First.agree (e : First X Y i) (j : Nat) (endPt : s+j+1 < i) :
    window X s j = window Y s j := by
  unfold window
  rw [e.earlier (s+j+1) endPt,e.earlier (s+j) (by omega)]

theorem First.last_diff (e : First X Y i) (eq : s+(L+1) = i) :
    window X s L ≠ window Y s L := by
  have bounds := e.bound
  have x := X.spacing (s+L) (by omega)
  have y := Y.spacing (s+L) (by omega)
  have prior := e.earlier (s+L) (by omega)
  unfold window
  rw [← Nat.add_assoc] at eq
  have ne := e.differs
  rw [← eq] at ne
  omega

theorem original_overlap (e : First X Y i) (ph : 0 < h)
    (testL : Guard (window X (start i h)) (width i h) (finalGap X i h) (finalGap Y i h) left)
    (testR : Guard (window Y (start i h)) (width i h) (finalGap X i h) (finalGap Y i h) right) :
    Clear X (start i h) (width i h) h left ∨ Clear Y (start i h) (width i h) h right := by
  obtain ⟨w,back,full⟩ := geometry e ph
  rw [w] at testL testR back ⊢
  exact one_sided (Nat.le_trans (Nat.le_of_eq back) e.bound) full
    (fun j lt => e.agree j (by omega)) (e.last_diff back) testL testR

theorem modulo_overlap (e : First X Y i) (ph : 0 < h) {q r : Values}
    (testL : Distinguishes (window X (start i h)) q (width i h) (finalGap X i h) (finalGap Y i h))
    (testR : Distinguishes (window Y (start i h)) r (width i h) (finalGap X i h) (finalGap Y i h)) :
    Clear X (start i h) (width i h) h (modulo (window X (start i h)) q) ∨
    Clear Y (start i h) (width i h) h (modulo (window Y (start i h)) r) :=
  original_overlap e ph (guard_modulo testL) (guard_modulo testR)

end GapCore.Overlap

/-! ## GapCore.Signs -/

/-! The finite signed coefficients used before the moment estimate.
Each stream has at most one start at each time by strict spacing. -/

namespace GapCore.Overlap

variable {N k h i s m L x y z : Nat} {X Y : Stream N k} {test left right : Test}

def Hit (X : Stream N k) (s m : Nat) (test : Test) (x : Nat) :=
  ∃ z, Passing X s m test z ∧ X.time z = x

theorem unique_time (X : Stream N k) (pk : 0 < k) (a : y ≤ N) (b : z ≤ N)
    (same : X.time y = X.time z) : y = z := by
  by_cases lt : y < z
  · exact False.elim ((Nat.ne_of_lt (strict X pk lt b)) same)
  by_cases gt : z < y
  · exact False.elim ((Nat.ne_of_lt (strict X pk gt a)) same.symm)
  omega

theorem earlier_hit (e : First X Y i) (endPt : s+m = i) (lt : x < X.time s)
    (hit : Hit X s m test x) : Hit Y s m test x := by
  obtain ⟨z,⟨fit,kind,pass⟩,atX⟩ := hit
  have early : z < s := by
    apply Nat.lt_of_not_ge
    intro ge
    have := spaced X ge (show z ≤ N by omega)
    omega
  refine ⟨z,⟨fit,kind,?_⟩,by rw [← e.earlier z (by omega),atX]⟩
  intro j hj
  rw [← e.agree (s := z) j (by omega)]
  exact pass j hj

noncomputable def indicator (P : Prop) : Int := by
  classical
  exact if P then 1 else 0

noncomputable def coefficient (X Y : Stream N k) (s m : Nat) (test : Test) (x : Nat) :=
  indicator (Hit X s m test x) - indicator (Hit Y s m test x)

def Signs (X Y : Stream N k) (s m h : Nat) (test : Test) :=
  (∀ x, x < X.time s → coefficient X Y s m test x = 0) ∧
  coefficient X Y s m test (X.time s) = 1 ∧
  (∀ x, X.time s < x → x < X.time s + k*h → coefficient X Y s m test x ≤ 0)

theorem signed_start (e : First X Y i) (pk : 0 < k) (endPt : s+(L+1) = i)
    (ok : Guard (window X s) (L+1) (window X s L) (window Y s L) test)
    (accept : ∀ j, j < L+1 → test j (window X s j)) (clear : Clear X s (L+1) h test) :
    Signs X Y s (L+1) h test := by
  classical
  have fit : s+(L+1) ≤ N := Nat.le_trans (Nat.le_of_eq endPt) e.bound
  have same := e.earlier s (by omega)
  refine ⟨?_,?_,?_⟩
  · intro x lt
    have iff : Hit X s (L+1) test x ↔ Hit Y s (L+1) test x :=
      ⟨earlier_hit e endPt lt,earlier_hit e.symm endPt (by omega)⟩
    rw [coefficient,iff,Int.sub_self]
  · have yes : Hit X s (L+1) test (X.time s) := ⟨s,⟨fit,Iff.rfl,accept⟩,rfl⟩
    have no : ¬ Hit Y s (L+1) test (X.time s) := by
      rintro ⟨z,⟨enough,_,pass⟩,atz⟩
      have ez := unique_time Y pk (show z ≤ N by omega) (show s ≤ N by omega) (atz.trans same)
      subst z
      exact e.last_diff endPt (ok _ (Nat.lt_succ_self L) _ (.inr rfl) (pass _ (Nat.lt_succ_self L)))
    simp [coefficient,indicator,yes,no]
  · intro x after near
    have no : ¬ Hit X s (L+1) test x := by
      rintro ⟨z,p,rfl⟩
      exact Nat.not_lt_of_ge (clear z p after) near
    simp only [coefficient,indicator,if_neg no]
    split <;> decide

theorem window_signs (e : First X Y i) (pk : 0 < k) (ph : 0 < h) {q r : Values}
    (testL : Distinguishes (window X (start i h)) q (width i h) (finalGap X i h) (finalGap Y i h))
    (testR : Distinguishes (window Y (start i h)) r (width i h) (finalGap X i h) (finalGap Y i h)) :
    Signs X Y (start i h) (width i h) h (modulo (window X (start i h)) q) ∨
    Signs Y X (start i h) (width i h) h (modulo (window Y (start i h)) r) := by
  have side := modulo_overlap e ph testL testR
  obtain ⟨w,back,_⟩ := geometry e ph
  rw [w] at side testL testR back ⊢
  rcases side with a|b
  · exact .inl (signed_start e pk back (guard_modulo testL) (fun _ _ => rfl) a)
  exact .inr (signed_start e.symm pk back (swap_guard (guard_modulo testR)) (fun _ _ => rfl) b)

end GapCore.Overlap

/-! ## GapCore.Stress -/

/-! Small witnesses for what would go wrong under weaker hypotheses.
Both safeguards are present in the pinned manuscripts. -/

namespace GapCore.Stress

def counters : Probes Bool Bool Nat where
  init _ := 0
  step p a n := if a = p then n+1 else n

def red : Family Bool := fun p => p = false
def blue : Family Bool := fun p => p = true
def V := [false,true,false,false]
def Z := [false,false,true,false]

theorem red_change (s : Bool → Nat) (a : Bool) : counters.change red s a ↔ a = false := by
  simp [Probes.change,red,counters,Probes.next]

theorem blue_change (s : Bool → Nat) (a : Bool) : counters.change blue s a ↔ a = true := by
  simp [Probes.change,blue,counters,Probes.next]

theorem both_change (s : Bool → Nat) (a : Bool) : counters.change (Join red blue) s a := by
  refine ⟨a,?_,?_⟩
  · cases a <;> simp [Join,red,blue]
  · simp [counters,Probes.next]

theorem trace_all (w : List Bool) : counters.profile (Join red blue) w = w := by
  classical
  have aux (s : Bool → Nat) : counters.traceFrom (Join red blue) id s w = w := by
    induction w generalizing s with
    | nil => rfl
    | cons a w ih => rw [Probes.from_cons,if_pos (both_change _ _),ih]
  exact aux _

theorem red_kept (w : List Bool) (i : Nat) :
    counters.Kept red w i ↔ w[i]? = some false := by simp [Probes.Kept,red_change]

/-- Separate agreement, even on trimmed inputs, permits an intrusion. -/
theorem separate_fails :
    counters.Trimmed red V ∧ counters.Trimmed red Z ∧
    counters.profile red V = counters.profile red Z ∧
    counters.profile blue V = counters.profile blue Z ∧
    counters.Protected red V 1 2 ∧
    ¬ ∃ k, counters.Protected red (counters.profile (Join red blue) Z) 1 k := by
  classical
  have last : counters.Slot red Z 1 1 := by
    refine ⟨(red_kept _ _).mpr rfl,?_⟩
    rw [show (1:Nat) = 0+1 by rfl,counters.rank_kept ((red_kept Z 0).mpr rfl),counters.rank_zero]
  refine ⟨⟨(red_kept _ _).mpr rfl,(red_kept _ _).mpr rfl⟩,
    ⟨(red_kept _ _).mpr rfl,(red_kept _ _).mpr rfl⟩,?_,?_,?_,?_⟩
  · simp [Probes.profile,Probes.trace,V,Z,Probes.from_cons,red_change]
  · simp [Probes.profile,Probes.trace,V,Z,Probes.from_cons,blue_change]
  · have one : counters.rank red V 2 = 1 := by
      simp [Probes.rank,Probes.profile,Probes.trace,V,Probes.from_cons,red_change]
    exact ⟨⟨(red_kept _ _).mpr rfl,one⟩,(red_kept _ _).mpr rfl,by
      rw [counters.rank_kept ((red_kept V 2).mpr rfl),one]⟩
  · rw [trace_all]
    rintro ⟨k,hx,hy⟩
    have e := counters.slot_unique hx last
    subst k
    have := (red_kept _ _).mp hy.1
    contradiction

open Overlap

def X : Stream 5 1 where
  time i := i
  zero := rfl
  spacing _ _ := Nat.le_refl _

def Y : Stream 5 1 where
  time i := if i ≤ 3 then i else 3+3*(i-3)
  zero := rfl
  spacing i hi := by split <;> split <;> omega

def moduli : Values := fun j => if j = 2 then 3 else 2

/-- At report 4 the last gaps are 1 and 3. Modulus 3 separates them
in the last slot. Modulus 2 in the preceding slot lets both shifts pass. -/
theorem final_only_fails :
    First X Y 4 ∧ start 4 2 = 1 ∧ width 4 2 = 3 ∧
    finalGap X 4 2 % moduli 2 ≠ finalGap Y 4 2 % moduli 2 ∧
    ¬ Clear X 1 3 2 (modulo (window X 1) moduli) ∧
    ¬ Clear Y 1 3 2 (modulo (window Y 1) moduli) := by
  have first : First X Y 4 := by
    refine ⟨by decide,?_,by decide⟩
    intro j lt
    simp [X,Y,show j ≤ 3 by omega]
  have px : Passing X 1 3 (modulo (window X 1) moduli) 2 := by
    refine ⟨by decide,by decide,?_⟩
    intro j lt
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl|rfl|rfl <;> rfl
  have py : Passing Y 1 3 (modulo (window Y 1) moduli) 2 := by
    refine ⟨by decide,by decide,?_⟩
    intro j lt
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl|rfl|rfl <;> rfl
  exact ⟨first,rfl,rfl,by decide,fun h => (by decide : ¬ X.time 1+1*2 ≤ X.time 2)
    (h _ px (by decide)), fun h => (by decide : ¬ Y.time 1+1*2 ≤ Y.time 2)
    (h _ py (by decide))⟩

end GapCore.Stress
