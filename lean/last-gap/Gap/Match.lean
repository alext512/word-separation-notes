import Gap.Marker
import Mathlib.Data.Nat.ModEq

/-! A filtered prefix matcher. In the nonzero case the stored residue
belongs to the list of allowed finishing phases. -/
namespace WordSeparation.Gap.Match
open scoped Classical
noncomputable section

variable {w x y : Bits} {a b p : ℕ} {D : List ℕ}

def ending (w x : Bits) (a : ℕ) :=
  a ≤ x.length ∧ ∀ i < a, w[i]? = x[x.length-a+i]?

theorem end_next (u : Bool) : ending w (x++[u]) (a+1) ↔ ending w x a ∧ w[a]? = some u := by
  simp only [ending,List.length_append,List.length_singleton]
  constructor
  · rintro ⟨le,h⟩
    refine ⟨⟨by omega,?_⟩,?_⟩
    · intro i hi
      have g := h i (by omega)
      rw [Nat.add_sub_add_right,List.getElem?_append_left (by omega)] at g
      exact g
    have g := h a (by omega)
    rw [show x.length+1-(a+1)+a=x.length by omega,List.getElem?_append_right le_rfl] at g
    simpa using g
  · rintro ⟨⟨le,h⟩,last⟩
    refine ⟨by omega,?_⟩
    intro i hi
    rw [Nat.add_sub_add_right]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|u
    · rw [Nat.sub_add_cancel le,List.getElem?_append_right le_rfl]
      simpa using last
    rw [List.getElem?_append_left (by omega)]
    exact h _ u

theorem suffix (h : ending w x b) (f : ending w y b) (le : a ≤ b) (g : ending w x a) :
    ending w y a := by
  obtain ⟨r,d⟩ := h
  obtain ⟨s,t⟩ := f
  refine ⟨by omega,?_⟩
  intro i hi
  have z := (d (b-a+i) (by omega)).symm.trans (t _ (by omega))
  rw [show x.length-b+(b-a+i)=x.length-a+i by omega,
      show y.length-b+(b-a+i)=y.length-a+i by omega] at z
  exact (g.2 i hi).trans z

def finish (w x : Bits) (p a : ℕ) := (x.length + (w.length-a))%p + 1

def allows (w x : Bits) (p : ℕ) (D : List ℕ) (a : ℕ) :=
  ending w x a ∧ (a=0 ∨ finish w x p a ∈ D)

theorem maximum (w x : Bits) (p : ℕ) (D : List ℕ) (l : 0 < w.length) :
    ∃ b < w.length, allows w x p D b ∧ ∀ a < w.length, allows w x p D a → a ≤ b := by
  have h : ∃ j : ℕ, ∃ a < w.length, allows w x p D a ∧ j=w.length-a :=
    ⟨_,0,l,⟨⟨Nat.zero_le _,by intros; omega⟩,.inl rfl⟩,rfl⟩
  obtain ⟨_,⟨b,hb,g,rfl⟩,first⟩ := first_exists h
  refine ⟨b,hb,g,?_⟩
  intro a ha f
  apply Nat.le_of_not_gt
  intro gt
  exact first (w.length-a) (by omega) ⟨a,ha,f,rfl⟩

def best (w x : Bits) (p : ℕ) (D : List ℕ) :=
  if h : 0 < w.length then Classical.choose (maximum w x p D h) else 0

theorem best_spec (l : 0 < w.length) (x : Bits) (p : ℕ) (D : List ℕ) :
    best w x p D < w.length ∧ allows w x p D (best w x p D) ∧
      ∀ a < w.length, allows w x p D a → a ≤ best w x p D := by
  rw [best,dif_pos l]
  exact Classical.choose_spec (maximum w x p D l)

def key (w : Bits) (p : ℕ) (D : List ℕ) (x : Bits) :=
  let a := best w x p D
  (a,if a=0 then x.length%p else finish w x p a)

theorem phase (e : key w p D x = key w p D y) : x.length ≡ y.length [MOD p] := by
  obtain ⟨a,b⟩ := Prod.mk.inj e
  rw [a] at b
  by_cases z : best w y p D = 0
  · simpa only [if_pos z] using b
  rw [if_neg z,if_neg z] at b
  exact Nat.ModEq.add_right_cancel' _ (Nat.succ.inj b)

theorem finish_eq (e : key w p D x = key w p D y) (a : ℕ) :
    finish w x p a = finish w y p a :=
  congrArg Nat.succ ((phase e).add_right (w.length-a))

theorem respected (e : key w p D x = key w p D y) (f : a < w.length)
    (g : allows w x p D a) : allows w y p D a := by
  have l : 0 < w.length := by omega
  obtain ⟨_,⟨hx,_⟩,t⟩ := best_spec l x p D
  have hy := (best_spec l y p D).2.1.1
  have eq : best w x p D = best w y p D := (Prod.mk.inj e).1
  rw [← eq] at hy
  exact ⟨suffix hx hy (t a f g) g.1,by rw [← finish_eq e]; exact g.2⟩

theorem next_allowed (e : key w p D x = key w p D y) (u : Bool) (f : a ≤ w.length)
    (g : allows w (x++[u]) p D a) : allows w (y++[u]) p D a := by
  cases a with
  | zero => exact ⟨⟨Nat.zero_le _,by intros; omega⟩,.inl rfl⟩
  | succ a =>
    have step (x : Bits) : finish w (x++[u]) p (a+1) = finish w x p a := by
      unfold finish
      rw [List.length_append,List.length_singleton,
        show x.length+1+(w.length-(a+1))=x.length+(w.length-a) by omega]
    have m := g.2.resolve_left (by omega)
    rw [step] at m
    obtain ⟨old,last⟩ := (end_next _).mp g.1
    have prev := respected e (by omega : a < w.length) ⟨old,.inr m⟩
    exact ⟨(end_next _).mpr ⟨prev.1,last⟩,.inr (by rw [step,← finish_eq e]; exact m)⟩

theorem next_key (l : 0 < w.length) (e : key w p D x = key w p D y) (u : Bool) :
    key w p D (x++[u]) = key w p D (y++[u]) := by
  obtain ⟨lx,ax,tx⟩ := best_spec l (x++[u]) p D
  obtain ⟨ly,ay,ty⟩ := best_spec l (y++[u]) p D
  have eq := Nat.le_antisymm (ty _ lx (next_allowed e u lx.le ax))
    (tx _ ly (next_allowed e.symm u ly.le ay))
  have g : (x++[u]).length ≡ (y++[u]).length [MOD p] := by
    rw [List.length_append,List.length_append]
    exact (phase e).add_right _
  dsimp only [key]
  rw [eq]
  congr 1
  split
  · exact g
  exact congrArg Nat.succ (g.add_right _)

end
end WordSeparation.Gap.Match
