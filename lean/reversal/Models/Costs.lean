import Models.Library
import Ratio.Transfer

/-! A statement in terms of actual Mathlib languages and minima. -/
namespace WordSeparation.Models
open ReversalCore WordSeparation.Ratio Real
universe u

variable {L n : ℕ} {a b : Word}

def dmin (a b : Word) (n : ℕ) := IsLeast {k | DLimit.{u} k a b} n
def nmin (a b : Word) (n : ℕ) := IsLeast {k | NLimit.{u} k a b} n

theorem dmin_iff : dmin.{u} a b n ↔ IsD a b n := by
  constructor
  · intro h
    exact ⟨d_equiv.{u}.mpr h.1,fun _ e => h.2 (d_equiv.{u}.mp e)⟩
  · intro h
    exact ⟨d_equiv.{u}.mp h.1,fun k e => h.2 k (d_equiv.{u}.mpr e)⟩

theorem nmin_iff : nmin.{u} a b n ↔ IsN a b n := by
  constructor
  · intro h
    exact ⟨n_equiv.{u}.mpr h.1,fun _ e => h.2 (n_equiv.{u}.mp e)⟩
  · intro h
    exact ⟨n_equiv.{u}.mp h.1,fun k e => h.2 k (n_equiv.{u}.mpr e)⟩

def ratios (L : ℕ) : Set ℝ :=
  {z | ∃ (a b : Word) (D d : ℕ), a.length = L ∧ b.length = L ∧ a ≠ b ∧
    dmin.{u} a b D ∧ nmin.{u} a b d ∧ z = (D:ℝ)/d}

theorem greatest (p : 0 < L) : IsGreatest (ratios.{u} L) (H L) := by
  obtain ⟨⟨a,b,D,d,h,l,e,u,v,w⟩,high⟩ := H_spec p
  refine ⟨⟨a,b,D,d,h,l,e,dmin_iff.mpr u,nmin_iff.mpr v,w⟩,?_⟩
  rintro _ ⟨a,b,D,d,h,l,e,x,y,rfl⟩
  exact high a b D d h l e (dmin_iff.mp x) (nmin_iff.mp y)

theorem transfer (hn : 2 ≤ n) (length : (hS n:ℝ) * exp (601000*(log n)^2) ≤ L) :
    ∃ (a b : Word) (D R d e : ℕ), a ≠ b ∧ a.length = L ∧ b.length = L ∧
      (∀ i, a.count i = b.count i) ∧ dmin.{u} a b D ∧ dmin.{u} a.reverse b.reverse R ∧
      nmin.{u} a b d ∧ nmin.{u} b a e ∧ n < D ∧ R ≤ states n ∧ d ≤ states n ∧
      e ≤ states n ∧ log n / log 2 < (d:ℝ) ∧ log n / log 2 < (e:ℝ) ∧
      (16 ≤ n → (states n:ℝ) ≤ 2*log n / log 2 + 74*log (log n)) := by
  obtain ⟨a,b,D,R,d,e,w,h,g,s,t,p⟩ := WordSeparation.Ratio.transfer hn length
  exact ⟨a,b,D,R,d,e,w.distinct,w.left,w.right,w.counts,dmin_iff.mpr h,
    dmin_iff.mpr g,nmin_iff.mpr s,nmin_iff.mpr t,p⟩

end WordSeparation.Models
