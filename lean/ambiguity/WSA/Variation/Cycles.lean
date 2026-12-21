import WSA.Variation.Lambda

/-! Cardinality of a cycle, its splitting after powering and the total size of distinct active primes. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

namespace Cycles
open Finset Function
variable {Q : Type} [Fintype Q] {f : Perm Q} {i j : Q} {s : Finset Q} {q b p t : ℕ}

def points (f : Perm Q) (i : Q) : Finset Q := univ.filter (· ∈ orbit f i)

theorem mem : j ∈ points f i ↔ j ∈ orbit f i := by simp [points]

theorem card (f : Perm Q) (i : Q) : (points f i).card = minimalPeriod f i := by
  let d := minimalPeriod f i
  have E : points f i = (range d).image (fun n => f^[n] i) := by
    ext x
    rw [mem,mem_image]
    exact ⟨fun h => by obtain ⟨a,l,r⟩ := orbit_short h; exact ⟨a,mem_range.mpr l,r⟩,
      fun ⟨a,_,h⟩ => ⟨a,h⟩⟩
  rw [E,card_image_of_injOn,card_range]
  intro a x b y u
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (mem_range.mp x) (mem_range.mp y)).mp u

theorem partition (s : Finset Q) (f : Perm Q)
    (h : ∀ i ∈ s, ∀ j ∈ orbit f i, j ∈ s) :
    ∑ i ∈ s.image (leader f), minimalPeriod f i = s.card := by
  refine Eq.trans ?_ (Finset.card_eq_sum_card_fiberwise
    (f := leader f) (s := s) (t := s.image (leader f)) (fun _ => mem_image_of_mem _)).symm
  apply sum_congr rfl
  intro i e
  obtain ⟨k,l,rfl⟩ := mem_image.mp e
  rw [period_eq (leader_mem f k),← card]
  congr 1
  ext j
  rw [mem,mem_filter,leader_iff]
  exact ⟨fun a => ⟨h k l j a,a⟩,And.right⟩

omit [Fintype Q] in
theorem power_subset (f : Perm Q) (n : ℕ) {i j : Q} (h : j ∈ orbit (f^n) i) :
    j ∈ orbit f i := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨n*a,by rw [Perm.coe_pow,iterate_mul]⟩

theorem split (f : Perm Q) (i : Q) (n : ℕ) (nz : n ≠ 0) :
    ((points f i).image (leader (f^n))).card = (minimalPeriod f i).gcd n ∧
    ∀ x ∈ points f i, minimalPeriod (f^n) x =
      minimalPeriod f i / (minimalPeriod f i).gcd n := by
  let d := minimalPeriod f i
  let m := d.gcd n
  let c := d/m
  have step : ∀ x ∈ points f i, minimalPeriod (f^n) x = c := by
    intro x h
    rw [Perm.coe_pow,minimalPeriod_iterate_eq_div_gcd nz,period_eq (mem.mp h)]
  refine ⟨?_,step⟩
  have count := partition (points f i) (f^n) (fun x mx y my =>
    mem.mpr (by rw [← orbit_eq (mem.mp mx)]; exact power_subset f n my))
  have eq : ((points f i).image (leader (f^n))).card * c = d := by
    rw [show d = (points f i).card from (card f i).symm,← count,← smul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro j e
    obtain ⟨x,mx,rfl⟩ := mem_image.mp e
    rw [period_eq (leader_mem _ _),step x mx]
  have pc : 0 < c := by
    rw [← step i (mem.mpr (orbit_self _ _))]
    exact period_pos _ _
  apply Nat.eq_of_mul_eq_mul_right pc
  exact eq.trans (Nat.mul_div_cancel' (Nat.gcd_dvd_left d n)).symm

theorem split_large (size : Fintype.card Q ≤ q) (hb : 2 ≤ b) (h : q ≤ b^2)
    (g : p.Prime) (l : b < p) (e : p ∣ minimalPeriod f i) :
    ((points f i).image (leader (f^PrimePower.power q b))).card = minimalPeriod f i / p ∧
    ∀ x ∈ points f i, minimalPeriod (f^PrimePower.power q b) x = p := by
  have u := period_pos f i
  have v := minimalPeriod_le_card (f := (f : Q → Q)) (x := i) |>.trans size
  have a := (PrimePower.unique_large u v hb h g l e).2.2.1
  have w := (u.trans_le (v.trans (PrimePower.minimal q b).1)).ne'
  obtain ⟨k,z⟩ := split f i _ w
  refine ⟨k.trans a,fun x r => (z x r).trans ?_⟩
  rw [a]
  obtain ⟨m,hm⟩ := e
  have pm : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ u : 0 < p*m)
  rw [hm,Nat.mul_div_cancel_left _ g.pos,Nat.mul_div_cancel _ pm]
def reps (f : Perm Q) : Finset Q := univ.image (leader f)

def moving (f : Perm Q) : Finset Q := (reps f).filter (fun i => f i ≠ i)

def primes (f : Perm Q) : Finset ℕ := (moving f).image (minimalPeriod f)

def denominator (f : Perm Q) : ℕ := ∏ i ∈ reps f, minimalPeriod f i

theorem mem_reps : i ∈ reps f ↔ leader f i = i := by
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact leader_id f x
  · exact fun h => mem_image.mpr ⟨_,mem_univ _,h⟩

theorem moving_le (h : PrimeCycles f t) : (moving f).card ≤ t := by
  obtain ⟨s,u,m⟩ := h.2
  have g : moving f ⊆ s.image (leader f) := by
    intro i hi
    obtain ⟨w,n⟩ := mem_filter.mp hi
    obtain ⟨j,l,v⟩ := m i n
    exact mem_image.mpr ⟨j,l,(leader_eq v).symm.trans (mem_reps.mp w)⟩
  exact (card_le_card g).trans (card_image_le.trans u)

theorem prime_mem : p ∈ primes f ↔ ∃ i : Q, f i ≠ i ∧ minimalPeriod f i = p := by
  constructor
  · intro h
    obtain ⟨i,m,e⟩ := mem_image.mp h
    exact ⟨i,(mem_filter.mp m).2,e⟩
  · rintro ⟨i,h,rfl⟩
    have u := period_eq (leader_mem f i)
    apply mem_image.mpr
    refine ⟨leader f i,mem_filter.mpr ⟨mem_reps.mpr (leader_id _ _),?_⟩,u⟩
    exact fun e => h (minimalPeriod_eq_one_iff_isFixedPt.mp
      (u.symm.trans (minimalPeriod_eq_one_iff_isFixedPt.mpr e)))

theorem primes_le (f : Perm Q) : ∑ p ∈ primes f, p ≤ Fintype.card Q := by
  have h := partition univ f (fun _ _ _ _ => mem_univ _)
  rw [card_univ] at h
  exact le_trans (sum_image_le_of_nonneg (s := moving f) (g := minimalPeriod f)
    (f := id) (fun _ _ => Nat.zero_le _)) ((sum_le_sum_of_subset
      (show moving f ⊆ reps f from filter_subset _ _)).trans_eq h)

theorem denominator_pos (f : Perm Q) : 0 < denominator f :=
  prod_pos fun i _ => period_pos f i

theorem denominator_le (h : PrimeCycles f t) (size : Fintype.card Q ≤ q) (qp : 0 < q) :
    denominator f ≤ q^t := by
  have e : denominator f = ∏ i ∈ moving f, minimalPeriod f i := by
    symm
    apply prod_subset (filter_subset _ _)
    intro i m n
    exact minimalPeriod_eq_one_iff_isFixedPt.mpr
      (by change f i = i; by_contra g; exact n (mem_filter.mpr ⟨m,g⟩))
  rw [e]
  calc
    _ ≤ ∏ _i ∈ moving f, q := prod_le_prod' (fun _ _ => minimalPeriod_le_card.trans size)
    _ = _ := prod_const _
    _ ≤ _ := Nat.pow_le_pow_right qp (moving_le h)

end Cycles

end
end WSA
