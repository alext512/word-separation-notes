import WSA.Laws.Factor

/-! A one-step recurrence with one use of a shortest law at half the degree. -/
namespace WSA
open ReversalCore Equiv Finset
open scoped Classical
noncomputable section

namespace Laws

variable {C D : Code} {n b r : ℕ}

theorem shortest_code (n : ℕ) : ∃ A : Code, A.Universal n ∧ A.len = hS n := by
  obtain ⟨u,v,a,l,d,h⟩ := hS_spec n
  obtain ⟨A,i,j,t⟩ := Code.of_pair (u := u.reverse) (v := v.reverse)
    (by simp [a,l]) (fun e => d (List.reverse_injective e))
  refine ⟨A,?_,by rw [t,List.length_reverse,a]⟩
  intro Q _ cap T
  unfold Code.law Code.act
  rw [i,j]
  ext x
  rw [eval_run,eval_run,List.reverse_reverse,List.reverse_reverse]
  exact (h.down cap) (fun b => T b) (fun b => (T b).injective) x

theorem combined (h : Diameter.Budget n r b) (ok : Ready C n b)
    (recLaw : D.Universal (n/2)) :
    (combine C D n b h.positive).Universal n := by
  apply universal_trans
  intro Q _ _ cap T tr
  by_cases prim : Jordan.Primitive (reach T) univ
  · exact combine_primitive h cap prim ok D
  obtain ⟨R,fR,dR,U,φ,k,q,u,v,e,f⟩ := imprimitive tr prim
  exact quotient_step h q v cap e u f C recLaw

theorem recurrence (h : Diameter.Budget n r b) (price : C.len ≤ 2^(5000000*b))
    (ok : Ready C n b) :
    hS n ≤ 2^(5000057*b) * hS (n/2) := by
  obtain ⟨D,s,d⟩ := shortest_code (n/2)
  rw [← d]
  exact (Code.shortest _ (combined h ok s)).trans (combine_price h price D)

end Laws

end
end WSA
