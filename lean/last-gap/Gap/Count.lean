import Gap.Reader
import Gap.Streams
import Gap.Collision

/-! The two early outcomes before comparing interval statistics. -/
namespace WordSeparation.Gap
open GapCore ReversalCore WordSeparation.Arithmetic.Clocks
open scoped Classical
noncomputable section

variable {w x y : Bits} {k e i a b q : ℕ}

theorem avoid_difference (ha : a ≤ 2^e) (hb : b ≤ 2^e) (ne : a ≠ b) :
    ∃ q, 2 ≤ q ∧ q ≤ 4*e+4 ∧ a%q ≠ b%q := by
  let u := a-b+(b-a)
  have size : 0 < u ∧ u ≤ 2^e := by unfold u; omega
  have pos := enough_options size.1 size.2 1
  obtain ⟨q,m⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  obtain ⟨ok,no⟩ := keep_iff.mp m
  have b := inside ok
  exact ⟨q,b.1,by omega,fun he => no (Nat.dvd_add (diff_dvd he.symm) (diff_dvd he))⟩

theorem signal_one (w x : Bits) (u : Bool) :
    Match.signal w 1 [1] (x++[u]) =
      if Occurs w (x++[u]) (x.length+1) then some 1 else none := by
  simp [Match.signal,lab,Nat.mod_one]

theorem tick_count (x : Bits) (u : Bool) (w : Bits) :
    (times w (x++[u])).length = (times w x).length +
      if Match.signal w 1 [1] (x++[u]) = some 1 then 1 else 0 := by
  rw [times_snoc,List.length_append,signal_one]
  split <;> simp

theorem separate_counts (l : w.length = 2*k) (pk : 0 < k)
    (len : 2*(x.length+1) ≤ 2^e) (xy : x.length = y.length)
    (ne : (times w x).length ≠ (times w y).length) :
    DAtMost ((1+2*k)*(4*e+4)) x y := by
  obtain ⟨q,p,s,d⟩ := avoid_difference
    ((times_bound w x).trans (by omega : x.length+1 ≤ 2^e))
    ((times_bound w y).trans (by omega)) ne
  let f := fun x => (times w x).length % q
  have h : Budget (4*e+4) f := bounded_nat fun x =>
    lt_of_lt_of_le (Nat.mod_lt _ (by omega : 0 < q)) s
  rw [← l,← Nat.mul_one w.length] -- expose the list of one phase
  apply Match.product (w:=w) (p:=1) (f:=f) (by omega) (by decide) [1] h _ d
  intro a b eq u sig
  dsimp only [f] at *
  rw [tick_count,tick_count,sig]
  exact Nat.ModEq.add_right _ eq

end
end WordSeparation.Gap
