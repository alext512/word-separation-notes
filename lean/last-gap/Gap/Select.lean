import Gap.Bridge
import Gap.Marker
import Gap.Scheme

/-! Produce a single short trace with unequal numbers of occurrences.
Take h=k·e and d=k. The proof permits h larger than the number of reports. -/
namespace WordSeparation.Gap
open GapCore GapCore.Overlap WordSeparation.Arithmetic.Moment
open scoped Classical
noncomputable section

variable {N k n m s e i p j : ℕ} {X Y : Stream N k} {q : Values}

def Split (k e : ℕ) (x y : List ℕ) := ∃ M : Scheme, M.good k e ∧ tally x M.accept ≠ tally y M.accept

theorem Split.swap {x y : List ℕ} (u : Split k e x y) : Split k e y x := by
  obtain ⟨M,h,b⟩ := u
  exact ⟨M,h,Ne.symm b⟩

theorem p_budget (pk : 0 < k) (pe : 0 < e) (len : m+1 ≤ 2*(k*e))
    (deg : j ≤ 1+k*(2*(2*e))) :
    2*(2*(e*(j+1))+2*(m+1)*(e+1)+1)+2 ≤ 44*k*e^2 := by
  have a : 1 ≤ k*e := Nat.mul_pos pk pe
  have b : j+1 ≤ 6*(k*e) := by
    rw [show k*(2*(2*e))=4*(k*e) by ring] at deg
    omega
  have c := Nat.mul_le_mul_left e b
  have d := Nat.mul_le_mul (Nat.mul_le_mul_left 2 len) (show e+1 ≤ 2*e by omega)
  have f : 1 ≤ k*e^2 := Nat.mul_pos pk (Nat.pow_pos pe)
  rw [show e*(6*(k*e))=6*(k*e^2) by ring] at c
  rw [show 2*(2*(k*e))*(2*e)=8*(k*e^2) by ring] at d
  rw [mul_assoc 44]
  omega

theorem split_one (pk : 0 < k) (pn : 0 < n) (pe : 0 < e)
    (wide : n ≤ k^4*e) (len : 2*(n+1) ≤ 2^e)
    (bx : X.time N ≤ n) (by' : Y.time N ≤ n) (fit : s+m ≤ N) (short : m+1 ≤ 2*(k*e))
    (a : Selected X Y s m (k*e) e q) :
    Split k e (record X) (record Y) := by
  let c := coefficient X Y s m (modulo (window X s) q)
  have l := (index_le X pk).trans bx
  have b : ∀ t ≤ n, |c t| ≤ 1 := by
    intro t _
    unfold c coefficient indicator
    split_ifs <;> decide
  obtain ⟨early,one,late⟩ := a.signs
  have d : n ≤ k^2*(k*(k*e)) := by rwa [show k^2*(k*(k*e)) = k^4*e by ring]
  obtain ⟨j,hj,nz⟩ := witness (Nat.mul_pos pk (Nat.mul_pos pk pe)) d pn
    (bounded X bx (by omega : s ≤ N)) b early one late (sign_room len)
  have f := size_moment j (by omega : n+1 ≤ 2^e) b
  have pos := Int.natAbs_pos.mpr nz
  have lim : ∀ t < m+1, stamp X s t ≤ 2^e := by
    intro t lt
    exact (bounded X bx (by omega : s+t ≤ N)).trans (by omega)
  obtain ⟨p,U,hp,up,nd,sc,chi⟩ := main_clock (stamp_inc X pk fit)
    (by omega : m+1 ≤ 2^e) lim pos f
  have count := samples_small (by rw [record,stamps_length]; omega : (record X).length ≤ n+1)
    (by rw [record,stamps_length]; omega : (record Y).length ≤ n+1) len
  unfold c at nd
  rw [← as_moment pk bx by'] at nd
  obtain ⟨S,good,sm,ne⟩ := reach_plan pk pe fit (by omega) count a sc chi nd
  exact ⟨⟨S,p,window X s,q,hp,fun i h => (sm i h).1⟩,
    ⟨good,up.trans (p_budget pk pe short hj),fun i h => (sm i h).2⟩,ne⟩

theorem split_records (pk : 0 < k) (pn : 0 < n) (pe : 0 < e)
    (wide : n ≤ k^4*e) (len : 2*(n+1) ≤ 2^e)
    (bx : X.time N ≤ n) (by' : Y.time N ≤ n) (diff : record X ≠ record Y) :
    Split k e (record X) (record Y) := by
  have has : ∃ i ≤ N, X.time i ≠ Y.time i := by
    by_contra! same
    apply diff
    unfold record stamps
    apply List.map_congr_left
    intro i hi
    simpa [stamp] using same i (Nat.le_of_lt_succ (List.mem_range.mp hi))
  obtain ⟨i,⟨le,u⟩,low⟩ := first_exists has
  have d : First X Y i := ⟨le,fun j v => by
    by_contra ne
    exact low _ v ⟨by omega,ne⟩,u⟩
  have ph := Nat.mul_pos pk pe
  obtain ⟨_,endPt,_⟩ := geometry d ph
  have fit : start i (k*e)+width i (k*e) ≤ N := endPt.le.trans le
  have short : width i (k*e)+1 ≤ 2*(k*e) := by unfold width; omega
  rcases select_reference pk ph pe d bx by' len with ⟨q,h⟩|⟨q,h⟩
  · exact split_one pk pn pe wide len bx by' fit short h
  exact (split_one pk pn pe wide len by' bx fit short h).swap

end
end WordSeparation.Gap
