import SlidingPencil.Scales
import LayerPacking.Expansion

/-! Primary gluing with a common budget ceiling. All primes use a common
sizing function, but pay only for their own component. -/
namespace SlidingPencil
open LayerPacking
open BiasCompression Submodule
noncomputable section
universe u
variable {p : ℕ} {X Y Z : Type u} {W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

variable [Finite W] [IsAddCyclic W]

theorem pay_primary [Finite X] [Finite Y] [Finite Z]
    {T : Tri X Y Z W} {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z}
    (hp : p.Prime) (hX : Primary p X) (hY : Primary p Y) (hZ : Primary p Z)
    (hz : BoxZero T U V L) (d : ℕ)
    (c : size U V L ≤ (2:ℝ)^(3*d)*(d+1) * Real.log p) :
    Packed T (640 * (2:ℝ)^d*(d+1) * size U V L) := by
  rw [←div_le_iff₀ (lg_pos hp),←cod_size] at c
  have h := pack_cover hp hX hY hZ (primary hp hX hY hZ hz c)
  rw [cod_size,show 640*(size U V L / Real.log p)*2^d*(d+1)*Real.log p =
      640*(2:ℝ)^d*(d+1)*size U V L by have := lg_pos hp;field_simp] at h
  exact h

theorem glue_bound (W : Type*) [AddCommGroup W] [Finite W] [IsAddCyclic W]
    {radius factor : ℝ} (hr : 0 ≤ radius) (hf : 0 ≤ factor)
    (local_bound : ∀ {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
      [Finite X] [Finite Y] [Finite Z] {T : Tri X Y Z W}
      {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z}
      {p : ℕ}, p.Prime → Primary p X → Primary p Y → Primary p Z → BoxZero T U V L →
        size U V L ≤ radius * Real.log p → Packed T (factor * size U V L))
    (n : ℕ) (hn : 0 < n) :
    ∀ {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
      [Finite X] [Finite Y] [Finite Z] {T : Tri X Y Z W}
      {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z},
      Kills X n → Kills Y n → Kills Z n → BoxZero T U V L →
      size U V L ≤ radius*Real.log 2 →
      Packed T (factor * size U V L) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X Y Z _ _ _ _ _ _ T U V L kx ky kz hz c
    by_cases h : n = 1
    · subst n
      exact local_bound Nat.prime_two (primary_trivial kx)
        (primary_trivial ky) (primary_trivial kz) hz c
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
    have ra := local_bound hp (primary_tors X p r) (primary_tors Y p r) (primary_tors Z p r)
      (part_box hz (p^r)) ((le_trans (by linarith) (c.trans (mul_le_mul_of_nonneg_left hg (by positivity)))))
    have rb := ih b h₂ h₁ (killed_tors X b) (killed_tors Y b) (killed_tors Z b)
      (part_box hz b) (by linarith)
    apply (combine co kx ky kz ra rb).weaken
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left parts (by positivity)

theorem glue (n : ℕ) (hn : 0 < n) (d : ℕ) :
    ∀ {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
      [Finite X] [Finite Y] [Finite Z] {T : Tri X Y Z W}
      {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z},
      Kills X n → Kills Y n → Kills Z n → BoxZero T U V L →
      size U V L ≤ (2:ℝ)^(3*d)*(d+1)*Real.log 2 →
      Packed T (640 * (2:ℝ)^d*(d+1) * size U V L) := by
  refine @glue_bound.{u,_} W _ _ _ ((2:ℝ)^(3*d)*(d+1)) (640 * (2:ℝ)^d*(d+1))
    (by positivity) (by positivity) ?_ n hn
  intro X Y Z _ _ _ _ _ _ T U V L p hp hX hY hZ hz c
  exact pay_primary hp hX hY hZ hz d c

#print axioms glue

end
end SlidingPencil
