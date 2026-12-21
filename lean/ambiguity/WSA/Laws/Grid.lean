import WSA.Laws.Trials
import WSA.Diameter.Scale

/-! A short list of exponents covering a cutoff multiple times every individual number through n. -/
namespace WSA
open ReversalCore Equiv Finset
open scoped Classical
noncomputable section

namespace Laws

variable {n b r d : ℕ}

def width (n b : ℕ) := n/b + 1
def piece (n b i j : ℕ) := min n (i*width n b+j+1)
def exponent (n b i : ℕ) := Cutoff.power n b * ∏ j ∈ range (width n b), piece n b i j
def grid (n b : ℕ) := (List.range b).map (exponent n b)

theorem width_pos (n b : ℕ) : 0 < width n b := Nat.succ_pos _

theorem grid_cover (p : 0 < b) (pos : 0 < d) (size : d ≤ n) :
    ∃ e ∈ grid n b, Cutoff.power n b * d ∣ e := by
  let i := (d-1) / width n b
  let j := (d-1) % width n b
  have E : i*width n b+j+1 = d := by
    unfold i j
    rw [mul_comm,add_comm _ ((d-1)%_),Nat.mod_add_div]
    omega
  have c : i < b := by
    have q := Nat.mod_add_div n b
    have m := Nat.mod_lt n p
    have k : n < b*width n b := by rw [width,Nat.mul_succ]; omega
    exact (Nat.div_lt_iff_lt_mul (width_pos n b)).mpr (by omega)
  have f : piece n b i j = d := by rw [piece,E,min_eq_right size]
  have v := dvd_prod_of_mem (piece n b i)
    (mem_range.mpr (show j < width n b from Nat.mod_lt _ (width_pos _ _)))
  rw [f] at v
  exact ⟨_,List.mem_map.mpr ⟨i,List.mem_range.mpr c,rfl⟩,mul_dvd_mul (dvd_refl _) v⟩

theorem grid_positive (pos : 0 < n) (mem : d ∈ grid n b) : 0 < d := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  exact Nat.mul_pos (pos.trans_le (Cutoff.power_ge _ _))
    (prod_pos (fun _ _ => lt_min pos (Nat.succ_pos _)))

theorem grid_size (h : Diameter.Budget n r b) (mem : d ∈ grid n b) : d ≤ 2^(28*b) := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  have w : r*width n b ≤ 2*b := by
    have a := Diameter.log_cost h.pos h.square
    rw [width,Nat.mul_succ]
    have l := h.low
    omega
  have a : ∏ j ∈ range (width n b), piece n b i j ≤ 2^(2*b) := by
    refine (prod_le_prod (fun _ _ => Nat.zero_le _) (g := fun _ => 2^r)
        (fun _ _ => (min_le_left _ _).trans h.size)).trans ?_
    rw [prod_const,card_range,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) w
  refine (Nat.mul_le_mul (Cutoff.power_le h.pos h.sqrt) a).trans_eq ?_
  rw [← pow_add,show 26*b+2*b = 28*b by omega]

theorem grid_cost (h : Diameter.Budget n r b) : (trialCode (grid n b)).len ≤ 2^(30*b) := by
  refine (trials_cost (pow_pos (by decide) _) (fun _ => grid_size h)).trans ?_
  rw [grid,List.length_map,List.length_range]
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) b)).trans_eq ?_
  rw [← pow_mul,← pow_add,show 2*b+28*b = 30*b by omega]

theorem grid_law {M : Type} [Group M] {T : Bool → M}
    (p : 0 < b) (pos : 0 < d) (size : d ≤ n) (ord : ∀ i, T i^(Cutoff.power n b*d) = 1) :
    (trialCode (grid n b)).law T := by
  obtain ⟨e,m,q⟩ := grid_cover p pos size
  refine trials_law (grid_positive (pos.trans_le size) m) m (fun i => ?_)
  obtain ⟨j,rfl⟩ := q
  rw [pow_mul,ord i,one_pow]

end Laws

end
end WSA
