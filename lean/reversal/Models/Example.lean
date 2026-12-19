import Models.Either

/-! The two ordered NFA minima need not agree. An explicit six-bit
example tests both orientations of the model correspondence. -/
namespace WordSeparation.Models.Example
open ReversalCore
universe u

def a : Word := [false,false,false,false,true,false]
def b : Word := [false,false,true,false,false,false]

theorem single_path (T : RelationTable (Fin 1)) (w : Word) (i : Fin 1) :
    ReversalCore.Path T w i i ↔ ∀ bit ∈ w, T bit i i := by
  induction w with
  | nil => simp [ReversalCore.Path]
  | cons bit w ih =>
    rw [ReversalCore.Path,List.forall_mem_cons]
    constructor
    · rintro ⟨j,h,r⟩
      have e : j=i := Subsingleton.elim _ _
      subst j
      exact ⟨h,ih.mp r⟩
    · rintro ⟨h,r⟩
      exact ⟨i,h,ih.mpr r⟩

theorem single (v w : Word) : NAtMost 1 v w ↔ ∃ bit ∈ w, bit ∉ v := by
  constructor
  · rintro ⟨q,h,M,⟨t,fin,path⟩,no⟩
    have := M.start.isLt
    have size : q=1 := by omega
    subst q
    have eq : t = M.start := Subsingleton.elim _ _
    subst t
    by_contra! ne
    exact no ⟨M.start,fin,(single_path _ _ _).mpr (fun bit u =>
      (single_path _ _ _).mp path bit (ne bit u))⟩
  · rintro ⟨bit,h,m⟩
    let M : ReversalCore.NFA (Fin 1) := ⟨0,fun _ => True,fun x _ _ => x ∈ v⟩
    refine ⟨1,le_rfl,M,⟨M.start,trivial,(single_path _ _ _).mpr (fun _ x => x)⟩,?_⟩
    rintro ⟨j,_,path⟩
    have eq : j=M.start := Subsingleton.elim _ _
    subst j
    exact m ((single_path _ _ _).mp path bit h)

variable {q : ℕ} {R : Fin q → Fin q → Prop} {x y z s t : Fin q}

theorem shorten (size : q ≤ 2) (u : R x y) (v : R y z) (w : R z s) (h : R s t) :
    ∃ r, R x r ∧ R r t := by
  by_cases xz : x=z
  · exact ⟨s,xz.symm ▸ w,h⟩
  by_cases zt : z=t
  · exact ⟨y,u,zt ▸ v⟩
  by_cases ys : y=s
  · exact ⟨y,u,ys.symm ▸ h⟩
  have xt : x=t := by omega
  subst t
  rcases (show x=y ∨ x=s by omega) with rfl|rfl
  · exact ⟨_,u,u⟩
  · exact ⟨_,h,h⟩

theorem lengthen (size : q ≤ 2) (u : R x y) (v : R y z) (h : R s t) :
    ∃ i j, R s i ∧ R i j ∧ R j t := by
  by_cases ss : R s s
  · exact ⟨s,s,ss,ss,h⟩
  by_cases tt : R t t
  · exact ⟨t,t,h,tt,tt⟩
  by_cases ts : R t s
  · exact ⟨t,s,h,ts,h⟩
  have neq : s ≠ t := fun e => ss (e.symm ▸ h)
  by_cases ys : y=s
  · subst y
    rcases (show x=s ∨ x=t by omega) with e|e <;> subst x <;> contradiction
  have yt : y=t := by omega
  subst y
  rcases (show z=s ∨ z=t by omega) with e|e <;> subst z <;> contradiction

theorem forward_hard : ¬ NAtMost 2 a b := by
  rintro ⟨q,h,M,⟨t,fin,path⟩,no⟩
  simp only [a,ReversalCore.Path] at path
  obtain ⟨y,u,z,v,s,w,r,k,l,j,t',g,last⟩ := path
  subst t
  obtain ⟨m,e,f⟩ := shorten h u v w k
  obtain ⟨i,o,p,d,c⟩ := lengthen h u v g
  apply no
  exact ⟨t',fin,m,e,r,f,l,j,i,p,o,d,t',c,rfl⟩

theorem repeat_step (f : Fin 2 → Fin 2) (x : Fin 2) : f (f (f x)) = f x := by
  by_cases same : x = f x
  · rw [← same,← same,← same]
  rcases (show f (f x) = x ∨ f (f x) = f x by omega) with h|h
  · exact congrArg f h
  · exact (congrArg f h).trans h

theorem no_dfa : ¬ DAtMost 2 a b := by
  apply EqualAction.excludes
  intro T x
  simp only [a,b,run,repeat_step]

def counter : Table (Fin 3) := fun bit i => if bit then 0 else i+1

theorem count_d (x y : Word) (h : run counter x 0 ≠ run counter y 0) : DAtMost 3 x y :=
  ⟨3,le_rfl,⟨0,fun j => j = run counter x 0,counter⟩,rfl,Ne.symm h⟩

theorem reverse_easy : NAtMost 2 b a := by
  let M : ReversalCore.NFA (Fin 2) :=
    ⟨0,(· = 0),fun bit i j => if bit then j=0 else i=1 ∨ j=1⟩
  refine ⟨2,le_rfl,M,⟨0,rfl,1,Or.inr rfl,0,Or.inl rfl,0,rfl,
    1,Or.inr rfl,1,Or.inl rfl,0,Or.inl rfl,rfl⟩,?_⟩
  rintro ⟨t,eq,path⟩
  simp only [a,M,ReversalCore.Path,if_true,Bool.false_eq_true,if_false] at path
  change t=0 at eq
  obtain ⟨_,_,_,_,_,_,_,_,s,hs,r,hr,hr'⟩ := path
  have j : r=0 := hr'.trans eq
  rw [hs,j] at hr
  exact (by decide : ¬ ((0:Fin 2) = 1 ∨ (0:Fin 2) = 1)) hr

theorem costs : IsD a b 3 ∧ IsD a.reverse b.reverse 3 ∧ IsN a b 3 ∧ IsN b a 2 := by
  have forward : DAtMost 3 a b := count_d a b (by decide)
  have rev : DAtMost 3 a.reverse b.reverse := count_d a.reverse b.reverse (by decide)
  have lower {j : ℕ} (h : NAtMost j a b) : 3 ≤ j := by
    obtain ⟨q,hq,p⟩ := h
    exact Nat.lt_of_not_ge (fun le => forward_hard ⟨q,hq.trans le,p⟩)
  refine ⟨⟨forward,?_⟩,⟨rev,fun _ h => lower h.backward⟩,⟨rev.backward,fun _ => lower⟩,
    ⟨reverse_easy,?_⟩⟩
  · rintro j ⟨q,hq,p⟩
    exact Nat.lt_of_not_ge (fun le => no_dfa ⟨q,hq.trans le,p⟩)
  · intro j h
    have le := h.lower (n:=2) (fun u => no_dfa u.symm)
    exact Nat.lt_of_not_ge (fun m => Nat.not_le_of_lt le
      (show 2^j ≤ 2^1 from Nat.pow_le_pow_right (by decide : 0 < 2) m))

theorem languages : dmin.{u} a b 3 ∧ dmin.{u} a.reverse b.reverse 3 ∧
    nmin.{u} a b 3 ∧ nmin.{u} b a 2 ∧ nEither.{u} a b 2 := by
  obtain ⟨f,r,x,y⟩ := costs
  exact ⟨dmin_iff.mpr f,dmin_iff.mpr r,nmin_iff.mpr x,nmin_iff.mpr y,either_n x y⟩

end WordSeparation.Models.Example
