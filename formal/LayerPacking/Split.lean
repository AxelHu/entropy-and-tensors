import LayerPacking.Additivity

/-! All finite abelian groups, with absolute constants. -/
namespace LayerPacking
open BiasCompression Submodule
noncomputable section
universe u
variable {p : ℕ} {X Y Z : Type u} {W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

lemma killed_tors (X : Type u) [AddCommGroup X] (n : ℕ) : Kills (tors X n) n := by
  intro x
  exact Subtype.ext (mem_tors.mp x.property)

lemma primary_tors (X : Type u) [AddCommGroup X] (a k : ℕ) : Primary a (tors X (a^k)) :=
  fun x => ⟨k,killed_tors X _ x⟩

lemma primary_trivial (h : Kills X 1) : Primary 2 X := fun x => ⟨0,by rw [pow_zero];exact h x⟩

variable [Finite W] [IsAddCyclic W]

theorem all_primes (n : ℕ) (hn : 0 < n) (d : ℕ) :
    ∀ {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
      [Finite X] [Finite Y] [Finite Z] {T : Tri X Y Z W}
      {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z},
      Kills X n → Kills Y n → Kills Z n → BoxZero T U V L →
      size U V L ≤ (2:ℝ)^(5*d)*Real.log 2 →
      Packed T (384 * (4:ℝ)^d * size U V L) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X Y Z _ _ _ _ _ _ T U V L kx ky kz hz c
    by_cases h : n = 1
    · subst n
      exact pack_primary Nat.prime_two (primary_trivial kx)
        (primary_trivial ky) (primary_trivial kz) hz d c
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨r,b,hb,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
    have hr : r ≠ 0 := by
      intro e;apply hb;simpa [e,eq] using hd
    have h₁ : 0 < b := Nat.pos_of_ne_zero (fun h₀ => hn.ne' (by rw [eq,h₀,mul_zero]))
    have h₂ : b < n := by
      rw [eq]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow hr hp.one_lt) h₁
    have co := (hp.coprime_iff_not_dvd.mpr hb).pow_left r
    rw [eq] at kx ky kz
    have parts : size (inside U (p^r)) (inside V (p^r)) (inside L (p^r)) +
        size (inside U b) (inside V b) (inside L b) ≤ size U V L := by
      unfold size
      linarith [torsion_size co kx U,torsion_size co ky V,torsion_size co kz L]
    have ca := size_nonneg (inside U (p^r)) (inside V (p^r)) (inside L (p^r))
    have cb := size_nonneg (inside U b) (inside V b) (inside L b)
    have hg : Real.log 2 ≤ Real.log p :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
    have ra := pack_primary hp (primary_tors X p r) (primary_tors Y p r) (primary_tors Z p r)
      (part_box hz (p^r)) d ((le_trans (by linarith) (c.trans (mul_le_mul_of_nonneg_left hg (by positivity)))))
    have rb := ih b h₂ h₁ (killed_tors X b) (killed_tors Y b) (killed_tors Z b)
      (part_box hz b) (by linarith)
    apply (combine co kx ky kz ra rb).weaken
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left parts (by positivity)

#print axioms all_primes

end
end LayerPacking
