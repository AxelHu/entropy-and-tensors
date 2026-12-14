import BiasCompression.Trilinear

/-! Arithmetic for cyclic observations. -/
namespace LocalDecoder
open Finset
noncomputable section
variable {p n a b c d e t : ℕ} {ι : Type} [Fintype ι]

abbrev Cyc (p a : ℕ) := ZMod (p ^ a)

def dv (p a : ℕ) (z : ℤ) := (p:ℤ)^a ∣ z

lemma dv.zero (p a : ℕ) : dv p a 0 := dvd_zero _
lemma dv.base (p : ℕ) (z : ℤ) : dv p 0 z := by simp [dv]
lemma dv.cast (z : ℤ) : (z : Cyc p a) = 0 ↔ dv p a z := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
  rfl

variable {x y : ℤ}

lemma dv.weaken (h : dv p b x) (ha : a ≤ b) : dv p a x := (pow_dvd_pow (p:ℤ) ha).trans h
lemma dv.mul (h : dv p a x) (g : dv p b y) : dv p (a+b) (x*y) := by
  unfold dv; rw [pow_add]; exact mul_dvd_mul h g

lemma dv.add (h : dv p a x) (g : dv p a y) : dv p a (x+y) := dvd_add h g
lemma dv.sub (h : dv p a x) (g : dv p a y) : dv p a (x-y) := dvd_sub h g
lemma dv.scale (h : dv p a x) (n : ℕ) : dv p (n+a) ((p:ℤ)^n * x) :=
  dv.mul (dvd_refl _) h

lemma dv.shift (hp : p.Prime) {n : ℕ} : dv p (n+a) ((p:ℤ)^n*x) ↔ dv p a x := by
  unfold dv; rw [pow_add]
  exact mul_dvd_mul_iff_left (pow_ne_zero _ (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero))

lemma dv.drop (hp : p.Prime) {n : ℕ} (h : dv p b ((p:ℤ)^n * x)) (c : n+a ≤ b) :
    dv p a x := (dv.shift hp).mp (h.weaken c)

lemma dv.uncast (z : Cyc p a) [NeZero p] : ((z.val:ℤ) : Cyc p a) = z := by
  rw [Int.cast_natCast]; exact ZMod.natCast_zmod_val _

lemma dv.split (h : dv p a x) : ∃ y : ℤ, x = (p:ℤ)^a*y := h

lemma nondvd_mul (hp : p.Prime) (ha : ¬dv p (a+1) x) (hb : ¬dv p (b+1) y) :
    ¬dv p (a+b+1) (x*y) := by
  induction a generalizing x with
  | zero =>
    rw [zero_add]; simp only [zero_add,dv,pow_one] at ha
    exact fun h => hb ((show Prime (p:ℤ) by simpa [Int.prime_iff_natAbs_prime] using hp).pow_dvd_of_dvd_mul_left _ ha h)
  | succ a ih =>
    by_cases hx : (p:ℤ) ∣ x
    · obtain ⟨z,rfl⟩ := hx
      have s (k : ℕ) (w : ℤ) : dv p (k+1) ((p:ℤ)*w) ↔ dv p k w := by
        simpa [add_comm] using (dv.shift (n:=1) (a:=k) (x:=w) hp)
      rw [s] at ha
      rw [mul_assoc,show a+1+b+1=a+b+1+1 by omega,s]
      exact ih ha
    · exact fun h => hb ((show Prime (p:ℤ) by simpa [Int.prime_iff_natAbs_prime] using hp).pow_dvd_of_dvd_mul_left _ hx (h.weaken (by omega)))

def group (p : ℕ) (N : ι → ℕ) := ∀ i, Cyc p (N i)

instance (p : ℕ) (N : ι → ℕ) : AddCommGroup (group p N) := by
  unfold group; infer_instance

instance (p : ℕ) [NeZero p] (N : ι → ℕ) : Finite (group p N) := by
  unfold group; infer_instance

def project (p : ℕ) (N : ι → ℕ) : (ι → ℤ) →ₗ[ℤ] group p N where
  toFun x i := (x i : Cyc p (N i))
  map_add' x y := by funext i; exact Int.cast_add _ _
  map_smul' c x := by
    funext i
    change ((c*x i : ℤ) : Cyc p (N i)) = c • (x i : Cyc p (N i))
    rw [zsmul_eq_mul, Int.cast_mul]

omit [Fintype ι] in
lemma proj_onto (p : ℕ) [NeZero p] (N : ι → ℕ) : Function.Surjective (project p N) := by
  intro x
  exact ⟨fun i => (x i).val, funext fun i => dv.uncast _⟩

omit [Fintype ι] in
lemma proj_zero (p : ℕ) (N : ι → ℕ) (x : ι → ℤ) :
    project p N x = 0 ↔ ∀ i, dv p (N i) (x i) := by
  constructor
  · exact fun h i => (dv.cast _).mp (congrFun h i)
  · exact fun h => funext fun i => (dv.cast _).mpr (h i)

end
end LocalDecoder
