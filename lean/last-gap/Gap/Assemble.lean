import Gap.Single
import Gap.Select

/-! The finite bound for arbitrary binary inputs. Choose any positive
k and e with n ≤ k⁴e and 2(n+1) ≤ 2^e. No asymptotic threshold is needed. -/
namespace WordSeparation.Gap
open ReversalCore
open scoped Classical
noncomputable section

variable {w x y : Bits} {k e q n : ℕ}

def allowance (k e : ℕ) := 33346080*k*e^5

theorem combined (M : Scheme) (h : M.good k e) (l : w.length = 2*k)
    (pe : 0 < e) (bound : q ≤ 4*(2*e)+4) :
    (M.p + w.length*M.S.alphabet.length)*(M.cells.length*2*q) ≤ allowance k e := by
  rw [l]
  have a := Nat.add_le_add h.2.1 (Nat.mul_le_mul_left (2*k) h.1.2.2)
  have b := Nat.mul_le_mul (Nat.mul_le_mul_right 2 (M.cells_bound pe h)) (show q ≤ 12*e by omega)
  apply (Nat.mul_le_mul a b).trans
  unfold allowance
  exact le_of_eq (by ring)

theorem from_split (pk : 0 < k) (pe : 0 < e) (l : w.length = 2*k)
    (len : 2*(x.length+1) ≤ 2^e) (xy : x.length = y.length)
    (s : Split k e (times w x) (times w y)) : DAtMost (allowance k e) x y := by
  obtain ⟨M,h,d⟩ := s
  obtain ⟨q,p,u,ne⟩ := avoid_difference
    (M.limit w (by omega : x.length+1 ≤ 2^e)) (M.limit w (by omega : y.length+1 ≤ 2^e)) d
  exact relax (M.detect_one (by omega) (by omega) ne) (combined M h l pe u)

theorem enough (pe : 0 < e) : 24*k*e ≤ allowance k e := by
  apply Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 24 ≤ 33346080))
  simpa only [pow_one] using Nat.pow_le_pow_right pe (by decide : 1 ≤ 5)

theorem from_reports (pk : 0 < k) (pe : 0 < e) (pn : 0 < x.length)
    (wide : x.length ≤ k^4*e) (len : 2*(x.length+1) ≤ 2^e)
    (xy : x.length = y.length) (l : w.length = 2*k) (no : ¬ShortPeriod w k)
    (d : times w x ≠ times w y) : DAtMost (allowance k e) x y := by
  by_cases a : (times w x).length = (times w y).length
  · have b := times_pos w x
    let N := (times w x).length - 1
    have r : (times w x).length = N+1 := by unfold N; omega
    obtain ⟨X,bx,vx⟩ := realize l no r
    obtain ⟨Y,by',vy⟩ := realize l no (a.symm.trans r)
    apply from_split pk pe l len xy
    rw [← vx,← vy]
    exact split_records pk pn pe wide len bx (by omega) (by rwa [vx,vy])
  apply relax (separate_counts l pk len xy a)
  have f := Nat.mul_le_mul (show 1+2*k ≤ 3*k by omega) (show 4*e+4 ≤ 8*e by omega)
  rw [show 3*k*(8*e)=24*k*e by ring] at f
  exact f.trans (enough (k:=k) pe)

theorem finite_bound (pk : 0 < k) (pe : 0 < e)
    (wide : x.length ≤ k^4*e) (len : 2*(x.length+1) ≤ 2^e)
    (xy : x.length = y.length) (ne : x ≠ y) :
    DAtMost (allowance k e) x y := by
  have pn : 0 < x.length := by
    by_contra! h
    exact ne ((List.eq_nil_of_length_eq_zero (by omega)).trans
      (List.eq_nil_of_length_eq_zero (by omega)).symm)
  rcases marker pk xy ne with ⟨i,hi,_,d⟩|⟨w,h|h⟩
  · apply relax (quick hi d)
    have j := Nat.mul_le_mul_left (24*k) (show 1 ≤ e by omega)
    exact le_trans (by omega) (enough (k:=k) pe)
  · exact from_reports pk pe pn wide len xy h.1 h.2.1 (times_distinct pk h)
  exact from_reports pk pe pn wide len xy h.1 h.2.1 (Ne.symm (times_distinct pk h))

end
end WordSeparation.Gap
