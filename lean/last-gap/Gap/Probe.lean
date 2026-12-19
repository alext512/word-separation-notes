import Finite.Gap

/-! A concrete probe is a finite list of counters. Each forwards a letter
to the next on just one side of a specified occurrence of its own symbol. -/
namespace WordSeparation.Gap
open GapCore

structure Gate (A : Type) where
  label : A
  rank : Nat
  right : Bool

abbrev Probe (A : Type) := List (Gate A)

namespace Probe
variable {A : Type} [DecidableEq A] {a b : A} {w : List A} {p : Probe A}
    {q r : List Nat} {n i : Nat}

def inc (g : Gate A) (a : A) (n : Nat) := n + unitAt g.label a

def sends (g : Gate A) (a : A) (n : Nat) :=
  if g.right then decide (g.rank ≤ n) else decide (inc g a n < g.rank)

def step : Probe A → A → List Nat → List Nat
  | [],_,q => q
  | _::_,_,[] => []
  | g::gs,a,n::ns => inc g a n :: if sends g a n then step gs a ns else ns

def names (p : Probe A) := p.map Gate.label
def zero (p : Probe A) := List.replicate p.length 0
def mass (_ : Probe A) (q : List Nat) := q.sum

def machine (A : Type) [DecidableEq A] : Probes A (Probe A) (List Nat) :=
  ⟨zero,step⟩

theorem injective (p : Probe A) (a : A) : ∀ q r, step p a q = step p a r → q = r := by
  induction p with
  | nil => exact fun _ _ h => h
  | cons g p ih =>
    rintro (_|⟨u,xs⟩) (_|⟨v,ys⟩) h
    · rfl
    · contradiction
    · contradiction
    obtain ⟨eq,h⟩ := List.cons.inj h
    have same := Nat.add_right_cancel (show u + unitAt g.label a = v + unitAt g.label a from eq)
    subst v
    congr 1
    split at h
    · exact ih _ _ h
    exact h

theorem progress (h : step p a q ≠ q) : q.sum < (step p a q).sum := by
  induction p generalizing q with
  | nil => exact False.elim (h rfl)
  | cons g p ih =>
    cases q with
    | nil => exact False.elim (h rfl)
    | cons n xs =>
      rw [step] at h ⊢
      by_cases t : sends g a n = true
      · rw [if_pos t] at h ⊢
        by_cases f : step p a xs = xs
        · rw [f] at h ⊢
          have j : inc g a n ≠ n := fun m => h (by rw [m])
          simp only [List.sum_cons,inc] at *
          omega
        have v := ih f
        simp only [List.sum_cons,inc]
        omega
      · rw [if_neg t] at h ⊢
        have j : inc g a n ≠ n := fun m => h (by rw [m])
        simp only [List.sum_cons,inc] at *
        omega

theorem named (h : step p a q ≠ q) : a ∈ names p := by
  induction p generalizing q with
  | nil => exact False.elim (h rfl)
  | cons g p ih =>
    by_cases same : g.label = a
    · simp [names,same]
    cases q with
    | nil => exact False.elim (h rfl)
    | cons n xs =>
      have ne : step p a xs ≠ xs := by
        intro e
        apply h
        simp [step,inc,unitAt,same,e]
      exact List.mem_cons_of_mem _ (ih ne)

theorem progress_list (ps : List (Probe A)) : (machine A).Progress ps mass :=
  fun _ _ _ _ h => progress h

theorem names_list (ps : List (Probe A)) : (machine A).Named ps names :=
  fun _ _ _ _ h => named h

def run (p : Probe A) : List Nat → List A → List Nat
  | q,[] => q
  | q,a::w => run p (step p a q) w

def output (p : Probe A) (w : List A) := run p (zero p) w

theorem evaluate (p : Probe A) (s : Probe A → List Nat) (w : List A) :
    (machine A).read s w p = run p (s p) w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih _

theorem evaluated (p : Probe A) (w : List A) :
    (machine A).read (machine A).init w p = output p w :=
  evaluate p _ w

def feed (g : Gate A) : Nat → List A → List A
  | _,[] => []
  | n,a::w =>
    let l := feed g (inc g a n) w
    if sends g a n then a::l else l

theorem cons_run (g : Gate A) (p : Probe A) (n : Nat) (q : List Nat) (w : List A) :
    run (g::p) (n::q) w = (n + freq w g.label) :: run p q (feed g n w) := by
  induction w generalizing n q with
  | nil => simp [run,feed,freq]
  | cons a w ih =>
    simp only [run,step,ih,feed,freq,total_cons,inc,Nat.add_assoc]
    split <;> rfl

theorem cons_output (g : Gate A) (p : Probe A) (w : List A) :
    output (g::p) w = freq w g.label :: output p (feed g 0 w) := by
  unfold output zero
  rw [List.length_cons,List.replicate_succ,cons_run,Nat.zero_add]

def ok (w : List A) (budget : Nat) (p : Probe A) :=
  p.length ≤ budget+1 ∧ (output p w).sum ≤ budget

end Probe
end WordSeparation.Gap
