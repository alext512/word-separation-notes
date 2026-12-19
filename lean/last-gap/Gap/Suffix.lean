import Gap.Extend
import Gap.Sides

/-! Count suffixes by index. The empty suffix is the one live source.
An interval is counted at its actual right endpoint. -/
namespace WordSeparation.Gap
open GapCore
open scoped Classical
noncomputable section

def tails (x : List ℕ) := ends x ++ [[]]
def number (xs : List (List ℕ)) (P : List ℕ → Prop) := (GapCore.select xs P).length

variable {x w : List ℕ} {xs : List (List ℕ)} {P Q : List ℕ → Prop} {t : ℕ}

theorem past (b : ∀ i ∈ x, i < t) (m : w ∈ tails x) : ∀ i ∈ w, i < t := by
  rcases List.mem_append.mp m with h|h
  · exact fun i hi => b i ((mem_ends.mp h).2.mem hi)
  have := List.mem_singleton.mp h
  simp [this]

theorem ends_step (x : List ℕ) (t : ℕ) : ends (x++[t]) = (tails x).map (fun w => w++[t]) := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [List.cons_append,ends_cons,ih]
    simp [tails,ends_cons]

theorem num_eq (h : ∀ w ∈ xs, P w ↔ Q w) : number xs P = number xs Q := by
  unfold number GapCore.select
  congr 1
  apply List.filter_congr
  intro w m
  simp [h w m]

theorem num_empty (h : ∀ w ∈ xs, ¬ P w) : number xs P = 0 := by
  rw [num_eq (Q:=fun _ => False) (fun w m => iff_false_intro (h w m))]
  simp [number,GapCore.select]

theorem num_cond (u : Prop) [Decidable u] (h : ∀ w ∈ xs, P w ↔ Q w ∧ u) :
    number xs P = if u then number xs Q else 0 := by
  by_cases a : u
  · rw [if_pos a]
    exact num_eq (fun w m => by simp [h w m,a])
  rw [if_neg a]
  exact num_empty (fun w m d => a ((h w m).mp d).2)

theorem num_map (xs : List (List ℕ)) (f : List ℕ → List ℕ) (P : List ℕ → Prop) :
    number (xs.map f) P = number xs (fun x => P (f x)) := by
  simp [number,GapCore.select,List.filter_map,Function.comp_def]

theorem num_add (xs ys : List (List ℕ)) (P : List ℕ → Prop) :
    number (xs++ys) P = number xs P + number ys P := by
  simp [number,GapCore.select,List.filter_append]

namespace Scheme
variable (M : Scheme) {c : Cell}

def track (t : ℕ) (x : List ℕ) (c : Cell) :=
  number (tails x) (fun w => M.active t w c)

def hit (t : ℕ) (x : List ℕ) (c : Cell) :=
  number (ends x) (fun w => M.arrived t w c)

theorem track_cons (t : ℕ) (x : List ℕ) (c : Cell) :
    M.track t x c = number (ends x) (fun w => M.active t w c) +
      if c = source then 1 else 0 := by
  rw [track,tails,num_add]
  by_cases h : c = source <;> simp [number,GapCore.select,h,eq_comm]

theorem track_nil (t : ℕ) (c : Cell) : M.track t [] c = if c = source then 1 else 0 := by
  rw [track_cons,show number (ends []) (fun w => M.active t w c) = 0 by rfl,Nat.zero_add]

theorem track_source (t : ℕ) (x : List ℕ) : M.track t x source = 1 := by
  rw [track_cons,num_empty (fun _ m h => (mem_ends.mp m).1 (M.active_source h))]
  simp

theorem track_sink (t : ℕ) (x : List ℕ) : M.track t x M.sink = 0 :=
  num_empty (fun _ _ h => M.away h rfl)

theorem track_inner (t : ℕ) (x : List ℕ) (a : c ≠ source) (b : c ≠ M.sink) :
    M.track t x c = M.hit t x c := by
  rw [track_cons,if_neg a,Nat.add_zero,hit]
  exact num_eq (fun w _ => (M.before_sink t w b).symm)

theorem hit_sink (x : List ℕ) (t : ℕ) :
    tally (x++[t]) M.accept = tally x M.accept + M.hit t (x++[t]) M.sink := by
  change number (slices (x++[t])) M.accept = number (slices x) M.accept + _
  rw [slices_snoc,num_add]
  exact congrArg _ (num_eq (fun w _ => (M.at_sink t w).symm))

end Scheme
end
end WordSeparation.Gap
