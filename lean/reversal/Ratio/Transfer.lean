import Arithmetic.Log

/-! The exact maxima and both orientations of the transfer in (1)–(2). -/
namespace WordSeparation.Ratio
open ReversalCore WordSeparation.Returns Real

noncomputable section

variable {n L : ℕ}

private theorem attained (h : 0 < L) : ∃ c : ℕ × ℕ, IsH L c.1 c.2 := by
  obtain ⟨D,d,h⟩ := H_exists h
  exact ⟨(D,d),h⟩

def maximum (L : ℕ) : ℕ × ℕ :=
  if h : 0 < L then Classical.choose (attained h) else (0,1)

theorem maximum_spec (h : 0 < L) : IsH L (maximum L).1 (maximum L).2 := by
  rw [maximum,dif_pos h]
  exact Classical.choose_spec (attained h)

/-- The attained maximum D/d with the harmless convention H(0)=0. -/
def H (L : ℕ) : ℝ := ((maximum L).1:ℝ) / (maximum L).2

theorem H_nonneg (L : ℕ) : 0 ≤ H L := by unfold H; positivity

theorem H_spec (h : 0 < L) :
    (∃ (u v : Word) (D d : ℕ), u.length = L ∧ v.length = L ∧ u ≠ v ∧
      IsD u v D ∧ IsN u v d ∧ H L = (D:ℝ)/d) ∧
    ∀ (u v : Word) (D d : ℕ), u.length = L → v.length = L → u ≠ v →
      IsD u v D → IsN u v d → (D:ℝ)/d ≤ H L := by
  have a := maximum_spec h
  constructor
  · obtain ⟨u,v,b,c,e,f,g⟩ := a.1
    exact ⟨u,v,_,_,b,c,e,f,g,rfl⟩
  · intro u v D d b c e f g
    have cand : Candidate L D d := ⟨u,v,b,c,e,f,g⟩
    exact (div_le_div_iff₀ (by exact_mod_cast cand.positive)
      (by exact_mod_cast a.1.positive)).mpr (by exact_mod_cast a.2 D d cand)

theorem large (hn : 2 ≤ n) (h : 0 < L) (room : hS n * multiplier n ≤ L) :
    (n:ℝ) < H L * states n := by
  have a := maximum_spec h
  unfold H
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by exact_mod_cast a.1.positive)]
  exact_mod_cast general_ratio hn room a

theorem room_of_real (hn : 2 ≤ n) {m : ℕ}
    (h : (m:ℝ) * exp (601000*(log n)^2) ≤ L) : m * multiplier n ≤ L := by
  exact_mod_cast (mul_le_mul_of_nonneg_left (real_overhead hn)
    (Nat.cast_nonneg (α:=ℝ) m)).trans h

/-- All the stated costs at every admissible length. The reader estimate
with leading coefficient 2 holds uniformly from n = 16 onward. -/
theorem transfer (hn : 2 ≤ n)
    (h : (hS n:ℝ) * exp (601000*(log n)^2) ≤ L) :
    ∃ (u v : Word) (D R d e : ℕ), Witness n (states n) L u v ∧
      IsD u v D ∧ IsD u.reverse v.reverse R ∧ IsN u v d ∧ IsN v u e ∧
      n < D ∧ R ≤ states n ∧ d ≤ states n ∧ e ≤ states n ∧
      log n / log 2 < (d:ℝ) ∧ log n / log 2 < (e:ℝ) ∧
      (16 ≤ n → (states n:ℝ) ≤ 2*log n / log 2 + 74*log (log n)) := by
  obtain ⟨u,v,w⟩ := finite_transfer hn (room_of_real hn h)
  obtain ⟨D,d,R,a,b,c,f,g,k,p⟩ := w.costs
  obtain ⟨_,e,_,_,j,_,_,_,l,q⟩ := w.swap.costs
  exact ⟨u,v,D,R,d,e,w,a,c,b,j,f,g,k,l,lg_cost hn p,lg_cost hn q,states_fine⟩

end
end WordSeparation.Ratio
