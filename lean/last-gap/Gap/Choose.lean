import Gap.Records
import Gap.Slots

/-! The two possible references use independent arrays. -/
namespace WordSeparation.Gap
open GapCore GapCore.Overlap

variable {N k n h m s z i e : ℕ} {X Y : Stream N k} {g q : Values}

def windows (X : Stream N k) (m : ℕ) := (List.range (N-m+1)).map (window X)

theorem index_le (X : Stream N k) (pk : 0 < k) : N ≤ X.time N := by
  have h := spaced X (Nat.zero_le N) (Nat.le_refl _)
  have f := Nat.le_mul_of_pos_left N pk
  rw [X.zero,zero_add,Nat.sub_zero] at h
  exact f.trans h

theorem gap_le (X : Stream N k) (fit : z+m ≤ N) (size : X.time N ≤ n)
    (j : ℕ) (u : j < m) : window X z j ≤ n :=
  Nat.le_trans (Nat.sub_le _ _) (bounded X size (by omega))

theorem all_le (fit : m ≤ N) (a : X.time N ≤ n) (w : Values)
    (hw : w ∈ windows X m) : ∀ j < m, w j ≤ n := by
  obtain ⟨z,l,rfl⟩ := List.mem_map.mp hw
  have t := List.mem_range.mp l
  exact gap_le X (by omega) a

def Guarded (X : Stream N k) (m e : ℕ) (g q : Values) :=
  ∀ z, z+m ≤ N → agrees m g q (window X z) → misses m g (window X z) ≤ e

structure Selected (X Y : Stream N k) (s m h e : ℕ) (q : Values) : Prop where
  bound : ∀ j < m, 2 ≤ q j ∧ q j ≤ 16*e+2
  left : Guarded X m e (window X s) q
  right : Guarded Y m e (window X s) q
  signs : Signs X Y s m h (modulo (window X s) q)

theorem options_both (pk : 0 < k) (pe : 0 < e) (fit : s+m ≤ N)
    (bx : X.time N ≤ n) (by' : Y.time N ≤ n) (l : 2*(n+1) ≤ 2^e)
    (hg : ∀ j < m, g j ≤ n) {A B : ℕ} (a : A ≤ n) (b : B ≤ n) :
    ∃ q, (∀ j < m, 2 ≤ q j ∧ q j ≤ 16*e+2) ∧ Distinguishes g q m A B ∧
      Guarded X m e g q ∧ Guarded Y m e g q := by
  have u := index_le X pk
  have p : n ≤ 2^e := by omega
  let ws := windows X m ++ windows Y m
  have ok : ∀ w ∈ ws, ∀ j < m, w j ≤ 2^e := by
    intro w f j t
    apply le_trans _ p
    rcases List.mem_append.mp f with f|f
    · exact all_le (by omega) bx _ f _ t
    exact all_le (by omega) by' _ f _ t
  have len : ws.length ≤ 2^e := by
    simp only [ws,windows,List.length_append,List.length_map,List.length_range]
    omega
  obtain ⟨q,f,d,hit⟩ := slot_moduli e m A B g ws pe (a.trans p) (b.trans p)
    (fun j t => (hg j t).trans p) ok len
  refine ⟨q,f,d,?_,?_⟩
  · intro z hz
    exact hit _ (List.mem_append.mpr (.inl
      (List.mem_map.mpr ⟨z,List.mem_range.mpr (by omega),rfl⟩)))
  intro z hz
  exact hit _ (List.mem_append.mpr (.inr
    (List.mem_map.mpr ⟨z,List.mem_range.mpr (by omega),rfl⟩)))

theorem select_reference (pk : 0 < k) (ph : 0 < h) (pe : 0 < e) (d : First X Y i)
    (bx : X.time N ≤ n) (by' : Y.time N ≤ n) (l : 2*(n+1) ≤ 2^e) :
    (∃ q, Selected X Y (start i h) (width i h) h e q) ∨
    (∃ q, Selected Y X (start i h) (width i h) h e q) := by
  obtain ⟨w,endPt,_⟩ := geometry d ph
  have fit : start i h + width i h ≤ N := Nat.le_trans (Nat.le_of_eq endPt) d.bound
  have left := gap_le X fit bx
  have right := gap_le Y fit by'
  have a : finalGap X i h ≤ n := left _ (by omega)
  have b : finalGap Y i h ≤ n := right _ (by omega)
  obtain ⟨q,fj,da,u,v⟩ := options_both pk pe fit bx by' l left a b
  obtain ⟨r,rj,db,c,t⟩ := options_both pk pe fit bx by' l right a b
  rcases window_signs d pk ph da db with yes|yes
  · exact .inl ⟨q,fj,u,v,yes⟩
  exact .inr ⟨r,rj,t,c,yes⟩

end WordSeparation.Gap
