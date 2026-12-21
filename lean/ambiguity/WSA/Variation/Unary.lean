import WSA.Variation.Front

/-! Unary walks between cyclic sites, including the two-sided boundary lemma. -/
namespace WSA
open ReversalCore Equiv
open scoped Classical
noncomputable section

variable {Q : Type} [Fintype Q] {T : Tab Q} {m n p q a b : ℕ} {x y z i j : Q}

omit [Fintype Q] in
theorem zero_walk (T : Tab Q) (m : ℕ) :
    Path T (zeroRun m) = rp (T false) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show zeroRun (m+1) = false :: zeroRun m from List.replicate_succ, path_cons,ih,rp_succ]

def CyclicSites (T : Tab Q) := {i | ∃ n : ℕ, 0 < n ∧ rp (T false) n i i}

theorem EU.unary_cut (e : EU T) (h : rp (T false) m x i) (g : rp (T false) n i y)
    (u : rp (T false) m x j) (v : rp (T false) n j y) : i = j := by
  rw [← zero_walk] at h g u v
  exact e.cut h g u v

/-- Two placements of a common wait force a return walk. -/
theorem EU.unary_back (e : EU T) (l : x ∈ CyclicSites T) (r : y ∈ CyclicSites T)
    (a : rp (T false) m x y) : ∃ n, rp (T false) n y x := by
  obtain ⟨p,hp,u⟩ := l
  obtain ⟨q,hq,v⟩ := r
  let N := m * (p*q)
  have size : m ≤ N := Nat.le_mul_of_pos_right _ (Nat.mul_pos hp hq)
  have i : rp (T false) N x x := rp_repeat u
    (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have j : rp (T false) N y y := rp_repeat v
    (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  obtain ⟨k,g,b⟩ := rp_split i (Nat.add_sub_of_le size)
  have z : rp (T false) N k y := by
    have t := rp_join b a
    rwa [Nat.sub_add_cancel size] at t
  exact ⟨N-m,(e.unary_cut g z a j) ▸ b⟩

theorem EU.unary_bridge (e : EU T) (l : x ∈ CyclicSites T) (r : y ∈ CyclicSites T)
    (u : rp (T false) a x z) (v : rp (T false) b z y) : z ∈ CyclicSites T := by
  obtain ⟨n,k⟩ := e.unary_back l r (rp_join u v)
  rcases Nat.eq_zero_or_pos a with d|g
  · subst a
    change x=z at u
    exact u ▸ l
  · exact ⟨b+n+a,by omega,rp_join (rp_join v k) u⟩

theorem EU.deep_cut (e : EU T) (size : Fintype.card Q ≤ q)
    (u : rp (T false) q x z) (v : rp (T false) q z y) : z ∈ CyclicSites T := by
  obtain ⟨i,_,m,a,_,p,_,_,b,c⟩ := spaced_loop size u (d := 1) (by simp)
  obtain ⟨j,l,n,_,_,g,_,k,h,_⟩ := spaced_loop size v (d := 1) (by simp)
  exact e.unary_bridge ⟨m,p,b⟩ ⟨n,g,h⟩ c k

theorem EU.cyclic_cut (e : EU T) (size : Fintype.card Q ≤ q) {u v : Word}
    (l : Path T (u ++ zeroRun q) x z) (r : Path T (zeroRun q ++ v) z y) :
    z ∈ CyclicSites T := by
  rw [path_append,zero_walk] at l r
  obtain ⟨_,_,a⟩ := l
  obtain ⟨_,b,_⟩ := r
  exact e.deep_cut size a b

/-- Uniqueness of cyclic endpoints at any prescribed unary time. -/
theorem EU.cyclic_target (e : EU T) (l : x ∈ CyclicSites T)
    (r : y ∈ CyclicSites T) (t : z ∈ CyclicSites T)
    (h : rp (T false) m x y) (g : rp (T false) m x z) : y = z := by
  rcases Nat.eq_zero_or_pos m with d|p
  · subst m
    exact (Eq.symm h).trans g
  obtain ⟨a,u⟩ := e.unary_back l r h
  obtain ⟨b,v⟩ := e.unary_back l t g
  have t1 := rp_join h u
  have t2 := rp_join g v
  have i := rp_join u (rp_repeat t1 (dvd_mul_right (m+a) (m+b-1)))
  have j := rp_join v (rp_repeat t2 (dvd_mul_right (m+b) (m+a-1)))
  have eq : a+(m+a)*(m+b-1) = b+(m+b)*(m+a-1) := by
    have h1 := Nat.mul_sub_one (m+a) (m+b)
    have h2 := Nat.mul_sub_one (m+b) (m+a)
    have l1 : m+a ≤ (m+a)*(m+b) := Nat.le_mul_of_pos_right _ (by omega)
    have l2 : m+b ≤ (m+b)*(m+a) := Nat.le_mul_of_pos_right _ (by omega)
    rw [mul_comm (m+b) (m+a)] at h2 l2
    omega
  rw [eq] at i
  exact e.unary_cut h i g j

end
end WSA
