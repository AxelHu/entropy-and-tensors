import FourCopies.Moments
import FourCopies.Absolute

/-!
Strictly positive copy counts are either absent or exactly the multiples
of 1, 2 or 4. We include the stronger gcd-closure statement.
-/
namespace FourCopies

theorem coprime_freq {x y : ℂ} {n m : ℕ} (p : n.Coprime m)
    (a : x^n=y^n) (b : x^m=y^m) : x=y := by
  by_cases z : y=0
  · rcases n with _|n
    · simp [Nat.Coprime] at p
      simpa [p] using b
    · simp [z] at a
      exact a.trans z.symm
  · have e : (x/y)^n = 1 := by rw [div_pow,(div_eq_one_iff_eq (pow_ne_zero _ z)).mpr a]
    have f : (x/y)^m = 1 := by rw [div_pow,(div_eq_one_iff_eq (pow_ne_zero _ z)).mpr b]
    have r := pow_gcd_eq_one.mpr ⟨e,f⟩
    rwa [p.gcd_eq_one,pow_one,div_eq_one_iff_eq z] at r

variable {R : Type*} [Ring R] [StarRing R] [Finite R]
variable {e : R} {n m : ℕ}

theorem coprime_cancel (u : IsUnit e) (p : n.Coprime m)
    (a : Works e n) (b : Works e m) : Similar 1 e := by
  letI := Fintype.ofFinite R
  have eq (c : AddChar R ℂ) : freq (weight e) c = freq (weight 1) c :=
    coprime_freq p (powered_freq u a c) (powered_freq u b c)
  obtain ⟨x,hx⟩ := detect eq 1
  exact ⟨x,by simpa [weight] using hx⟩

theorem gcd_works (u : IsUnit e) (a : Works e n) (b : Works e m) :
    Works e (n.gcd m) := by
  obtain ⟨r,s,p,hn,hm⟩ := Nat.exists_coprime n m
  rw [hn,regroup] at a
  rw [hm,regroup] at b
  exact coprime_cancel (u.map _) p a b

theorem works_four (s : Symm e) (u : IsUnit e) (pos : 0 < n) (h : Works e n) :
    Works e 4 :=
  (four_layout e).mpr (four_criterion s u ⟨0,pos⟩ h)

theorem existence (s : Symm e) (u : IsUnit e) :
    (∃ n, 0 < n ∧ Works e n) ↔ Reach e 1 ∧ Reach 1 e := by
  constructor
  · rintro ⟨k,p,w⟩
    exact (pair_test s u).mp (from_power s u ⟨0,p⟩ w)
  · intro h
    exact ⟨4,by decide,(four_layout e).mpr (positive_four s u ((pair_test s u).mpr h))⟩

theorem period (s : Symm e) (u : IsUnit e) (pos : 0 < n) :
    Works e n ↔ Works e (n.gcd 4) :=
  ⟨fun h => gcd_works u h (works_four s u pos h),fun h => multiple h (Nat.gcd_dvd_left _ _)⟩

theorem spectrum (s : Symm e) (u : IsUnit e) (h : ∃ n, 0<n ∧ Works e n) :
    ∃ d, d ∣ 4 ∧ ∀ n, Works e n ↔ d ∣ n := by
  classical
  let d := Nat.find h
  obtain ⟨p,w⟩ : 0 < d ∧ Works e d := Nat.find_spec h
  have all (k : ℕ) (v : Works e k) : d ∣ k := by
    have z := Nat.gcd_pos_of_pos_left k p
    have l : d ≤ d.gcd k := Nat.find_min' h ⟨z,gcd_works u w v⟩
    have eq := le_antisymm (Nat.le_of_dvd p (Nat.gcd_dvd_left d k)) l
    exact eq ▸ Nat.gcd_dvd_right d k
  exact ⟨d,all 4 (works_four s u p w),fun k => ⟨all k,multiple w⟩⟩

end FourCopies
