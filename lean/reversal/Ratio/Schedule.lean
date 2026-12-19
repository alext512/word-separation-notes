import Ratio.Rounds
import Ratio.Transfer

/-! Recover the manuscript's precise segment count and ceiling conventions. -/
namespace WordSeparation.Ratio
open ReversalCore WordSeparation.Returns Real

noncomputable section

variable {n k t L : ℕ}

theorem exact_lg (p : 0 < k) : lg k = ⌈log k / log 2⌉₊ := by
  have pos : 0 < (k:ℝ) := by exact_mod_cast p
  apply Nat.le_antisymm
  · have le := (div_le_iff₀ two_pos).mp (Nat.le_ceil (log k / log 2))
    rw [← log_pow] at le
    have d := (log_le_log_iff pos (by positivity)).mp le
    exact lg_le (by exact_mod_cast d)
  · apply Nat.ceil_le.mpr
    rw [div_le_iff₀ two_pos,← log_pow]
    exact log_le_log pos (by exact_mod_cast lg_ge k)

theorem exact_dimensions (hn : 2 ≤ n) :
    width n = ⌈2*log n/log 2⌉₊+4 ∧ delimiter n = ⌈log (8*(width n:ℝ))/log 2⌉₊ := by
  constructor
  · rw [width,exact_lg (by positivity),Nat.cast_mul,log_mul (by positivity) (by positivity),
      two_mul]
  · have f := width_low hn
    rw [delimiter,exact_lg (by omega),Nat.cast_mul,Nat.cast_ofNat]

theorem serves_suffix {X : List Word} {cs : List Piece} {q : Request n}
    (h : Serves X t q cs) (ys : List Piece) : Serves X t q (cs ++ ys) := by
  induction cs generalizing q with
  | nil => exact False.elim h
  | cons c cs ih =>
    rw [List.cons_append,Serves]
    exact Or.imp_right (fun a => ih a) h

def pool (n : ℕ) := members (width n) (delimiter n)
def zWord (n : ℕ) (cs : List Piece) := render (delimiter n) cs
def changes (n : ℕ) (cs : List Piece) := variants (pool n) (delimiter n) cs

theorem exact_schedule (hn : 2 ≤ n) :
    ∃ cs : List Piece, cs.length = rounds n ∧ (∀ c ∈ cs, Passing (pool n) c) ∧
      ∀ q : Request n, Serves (pool n) (delimiter n) q cs := by
  have hk : 2 ≤ width n := by have := width_low hn; omega
  have valid (s) (m : s ∈ pool n) := members_valid hk m
  have room : 2*(n*n) ≤ (pool n).length := (pool_bounds hn).1
  obtain ⟨cs,le,pass,all⟩ := schedule (X:=pool n) (t:=delimiter n)
    (by omega) (by omega) (members_order _ _) (fun s m => (valid _ m).len)
    room (rounds_enough hn)
  haveI : NeZero n := ⟨by omega⟩
  let q : Request n := (fun _ x => x,0,0)
  cases cs with
  | nil => exact False.elim (all q)
  | cons c cs =>
    let tail := List.replicate (rounds n-(c::cs).length) c
    refine ⟨(c::cs)++tail,?_,?_,fun a => serves_suffix (all a) tail⟩
    · rw [List.length_append,List.length_replicate]
      omega
    · intro a h
      rcases List.mem_append.mp h with u|u
      · exact pass _ u
      rw [show a = c from (List.mem_replicate.mp u).2]
      exact pass _ List.mem_cons_self

theorem exact_replacement (hn : 2 ≤ n) :
    ∃ cs : List Piece, cs.length = rounds n ∧ (∀ c ∈ cs, Passing (pool n) c) ∧
      Family (width n) (delimiter n) (zWord n cs) (changes n cs) ∧
      Replacement n (zWord n cs) (changes n cs) ∧
      delimiter n + 5 + (zWord n cs).length ≤ n^13 ∧ 2*(changes n cs).length ≤ n^16 := by
  obtain ⟨cs,l,p,a⟩ := exact_schedule hn
  have hk : 2 ≤ width n := by have := width_low hn; omega
  have valid (s) (m : s ∈ pool n) := members_valid hk m
  have rep := replacement_of_schedule a
  refine ⟨cs,l,p,⟨render_pass valid p,rep.nonempty (by omega),
    fun _ m => variant_flip valid p m⟩,rep,?_,?_⟩
  · refine le_trans (Nat.add_le_add_left (render_length valid p) _) ?_
    have le := l.le.trans (rounds_le hn)
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _) (block_bound hn)
  · apply le_trans _ (alphabet_bound hn)
    exact Nat.mul_le_mul_left _
      ((variants_length _ _ _).trans (Nat.mul_le_mul (l.le.trans (rounds_le hn))
        (pool_bounds hn).2))

theorem transfer_with_rounds (hn : 2 ≤ n) (h : (hS n:ℝ)*exp (601000*(log n)^2) ≤ L) :
    ∃ u v, Witness n (states n) L u v := by
  obtain ⟨cs,_,_,fmt,rep,len,num⟩ := exact_replacement hn
  obtain ⟨a,b,id,least⟩ := (hS_spec n).1
  let F := changes n cs
  let C := bits.product (numbers F.length)
  have size : C.size ≤ n^16 := by
    unfold C
    rw [Cover.product_size,numbers_size]
    exact num
  have ne : Nonempty (Silent F) :=
    ⟨false,⟨0,List.length_pos_iff.mpr fmt.nonempty⟩⟩
  obtain ⟨W,_,le,ret⟩ := full_returns hn (Silent F) C ne size
  have wk := width_low hn
  apply transfer_threshold (by omega) (delimiter_bounds hn).1 fmt rep ret id
  apply (threshold_le id.positive len le).trans
  rw [least]
  exact (Nat.mul_le_mul_left _ (budget_bound hn)).trans (room_of_real hn h)

end
end WordSeparation.Ratio
