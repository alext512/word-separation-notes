import WSA.Prime.Average
import WSA.Prime.Overlap

/-! Move strictly away from half the degree with a nontrivial commutator of prime-order powers. -/
namespace WSA
open Equiv Finset
open scoped Classical
noncomputable section

namespace Jordan

variable {p m : ℕ} [Fact p.Prime] {Q : Type} [Fintype Q] [DecidableEq Q]
  {G : Subgroup (Perm Q)} {W I : Finset Q} {g h : Perm Q}

theorem prime_dvd (ord : g^p = 1) (sub : I ⊆ g.support)
    (stable : ∀ x ∈ I, g x ∈ I) : p ∣ I.card := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases v : I.Nonempty
    · obtain ⟨x,a⟩ := v
      let S := univ.image (fun i : ZMod p => rot g i x)
      have c : S.card = p := by
        unfold S
        rw [card_image_of_injective _ (rot_inj ord (Perm.mem_support.mp (sub a))),
          card_univ,ZMod.card]
      have s : S ⊆ I := by
        intro y b
        obtain ⟨i,_,rfl⟩ := mem_image.mp b
        exact stable_pow stable a _
      have l : x ∈ S := mem_image.mpr ⟨0,mem_univ _,by simp⟩
      have u : I \ S ⊂ I := ⟨sdiff_subset,fun e => (mem_sdiff.mp (e a)).2 l⟩
      have w : ∀ y ∈ I \ S, g y ∈ I \ S := by
        intro y b
        obtain ⟨r,n⟩ := mem_sdiff.mp b
        refine mem_sdiff.mpr ⟨stable _ r,fun z => n ?_⟩
        obtain ⟨i,_,q⟩ := mem_image.mp z
        refine mem_image.mpr ⟨i-1,mem_univ _,?_⟩
        change rot g i x = g y at q
        apply g.injective
        rw [← Perm.mul_apply]
        have e : g * rot g (i-1) = rot g i := by
          calc
            _ = rot g (1 : ZMod p) * rot g (i-1) := by rw [rot_one]
            _ = _ := by rw [← rot_add ord,add_sub_cancel]
        rw [e,q]
      rw [← card_sdiff_add_card_eq_card s,c]
      exact dvd_add (ih _ u (u.1.trans sub) w) (dvd_refl _)
    · rw [not_nonempty_iff_eq_empty.mp v,card_empty]
      exact dvd_zero _

theorem prime_support_dvd (ord : g^p = 1) : p ∣ g.support.card :=
  prime_dvd ord (Subset.refl _) (fun _ a => Perm.apply_mem_support.mpr a)

theorem power_support (ord : g^p = 1) {i : ZMod p} (v : i ≠ 0) :
    (rot g i).support = g.support := by
  refine Subset.antisymm (Perm.support_pow_le g i.val) ?_
  obtain ⟨n,e⟩ := rot_sweep ord v 1
  rw [rot_one] at e
  have t := Perm.support_pow_le (rot g i) n
  rwa [e] at t

omit [Fintype Q] [DecidableEq Q] [Fact p.Prime] in
theorem rot_order (ord : g^p = 1) (i : ZMod p) : (rot g i)^p = 1 := by
  rw [rot,← pow_mul,mul_comm,pow_mul,ord,one_pow]

theorem overlap_noncomm (ord : g^p = 1) (r : I = g.support ∩ h.support)
    (low : 2*I.card < g.support.card) (hi : g.support.card < 2*I.card+p) :
    comm g h ≠ 1 := by
  intro e
  have sub : I ⊆ g.support := r ▸ inter_subset_left
  have stable : ∀ x ∈ I, g x ∈ I := by
    intro x a
    rw [r] at a ⊢
    obtain ⟨u,v⟩ := mem_inter.mp a
    exact mem_inter.mpr ⟨Perm.apply_mem_support.mpr u,comm_closed e v⟩
  have d := Nat.dvd_sub (prime_support_dvd ord) (dvd_mul_of_dvd_right (prime_dvd ord sub stable) 2)
  have L := Nat.le_of_dvd (by omega : 0 < g.support.card - 2*I.card) d
  omega

theorem Multi.margin (h : Multi G W 4) (hw : Supported G W) (i : g ∈ G)
    (ord : g^p = 1) (mv : g ≠ 1) (half : 2*g.support.card ≤ W.card)
    (big : 1000000 * (Nat.sqrt W.card + 1) ≤ p) :
    ∃ a ∈ G, a ≠ 1 ∧ 2*a.support.card + 100 ≤ W.card := by
  by_cases r : 2*g.support.card + 100 ≤ W.card
  · exact ⟨_,i,mv,r⟩
  obtain ⟨m,size⟩ := prime_support_dvd ord
  rw [mul_comm] at size
  have pos : 0 < m := by
    have q := Perm.one_lt_card_support_of_ne_one mv
    by_contra! e
    rw [show m = 0 by omega,zero_mul] at size
    omega
  obtain ⟨k,j,lo,hi⟩ := Selection.overlap hw h (hw _ i) size pos half (by omega) big
  let f := k*g*k⁻¹
  let I := g.support ∩ g.support.image k
  have sub : I ⊆ f.support := by unfold f; rw [conj_supp]; exact inter_subset_right
  have v : f ∈ G := G.mul_mem (G.mul_mem j i) (G.inv_mem j)
  have d : f.support.card = g.support.card := Perm.card_support_conj
  have power : f^p = 1 := by simp [f,conj_pow,ord]
  obtain ⟨u,a,b⟩ := power_choice ord (inter_subset_left : I ⊆ g.support) size
  obtain ⟨w,z,c⟩ := power_choice power sub (d.trans size)
  have eq : I = (rot g u).support ∩ (rot f w).support := by
    rw [power_support ord a,power_support power z]
    unfold f
    rw [conj_supp]
  change 2*I.card + 6*m + 200 < g.support.card at lo
  change 4*I.card ≤ 4*internal (rot g u) I + g.support.card + 4*m at b
  have S := power_support ord a
  refine ⟨_,comm_mem (rot_mem i u) (rot_mem v w),
    overlap_noncomm (rot_order ord u) eq (by rw [S]; omega) (by rwa [S]),?_⟩
  have q := comm_bound _ _ eq
  omega

end Jordan

end
end WSA
