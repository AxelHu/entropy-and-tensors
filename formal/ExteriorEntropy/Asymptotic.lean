import ExteriorEntropy.Uniform

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

lemma choose_loss (u : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℕ, 2 ≤ D ∧ 1-ε ≤ keep D^u := by
  obtain ⟨m,hm⟩ := exists_nat_ge ((u:ℝ)/ε)
  let D := m+2
  have hD : 2 ≤ D := by unfold D;omega
  have hd : (0:ℝ) < D := by positivity
  have h0 : (u:ℝ)/ε ≤ D := hm.trans (by exact_mod_cast (show m ≤ D by unfold D;omega))
  have h1 : (u:ℝ)/D ≤ ε := (div_le_iff₀ hd).mpr (by
    rw [mul_comm];exact (div_le_iff₀ he).mp h0)
  have h2 : 1-keep D = 1/(D:ℝ) := by rw [keep];field_simp;ring
  have h3 := one_add_mul_le_pow (show -2 ≤ keep D-1 by linarith [(keep_range hD).1]) u
  rw [add_sub_cancel] at h3
  refine ⟨D,hD,le_trans ?_ h3⟩
  rw [div_eq_mul_one_div,←h2] at h1
  linarith only [h1]

/-- Uniform two-regime inequality, with no ambient dimension restriction.
Sites are represented by kernels, so that their codimension is r.
The exterior spaces are spaces of alternating forms, in arbitrary characteristic. -/
theorem exterior_entropy (k : ℕ) (hk : 2 ≤ k) {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℕ, ∀ {K V : Type} [Field K] [AddCommGroup V] [Module K V]
      [FiniteDimensional K V] [Finite K] {s : Finset (Submodule K V)}
      {r : ℕ} {L : ℝ},
      uniform s r → s.Nonempty → R ≤ r → 0 ≤ L → L ≤ 1 →
      let z := amount s r L / r^2
      (1-ε)*min ((1+z)^k-1-L*z) (((k:ℝ)-L)*r*z) ≤
        (volume s k:ℝ)/r.choose k - 1 - L*((width s:ℝ)/r-1) := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm] at hj
  subst k
  obtain ⟨D,hD,hl⟩ := choose_loss ((j+2)^2+(j+2)) he
  obtain ⟨R,hR⟩ := uniform_cost j D hD
  refine ⟨R+1,?_⟩
  intro K V _ _ _ _ _ s r L hs hne hr hL hL'
  have hr' : 0 < r := by omega
  have hp : (0:ℝ) < r := by positivity
  have ht := hR hs hne (by omega) hL hL'
  have hh : L ≤ (↑(j+2:ℕ):ℝ) := by push_cast;linarith [Nat.cast_nonneg (α := ℝ) j]
  have hu := curve_pos hh hp.le (div_nonneg (amount_pos hs hne hr' hL') (sq_nonneg (r:ℝ)))
  have hx := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hp.le) hu).trans ht
  dsimp only
  apply le_of_mul_le_mul_left _ hp
  rw [←mul_assoc]
  apply hx.trans
  unfold raw
  rw [mul_div_assoc]
  have hq : (r:ℝ)*((width s:ℝ)/r) = width s := mul_div_cancel₀ _ hp.ne'
  linarith only [congrArg (fun z => L*z) hq]

end ExteriorEntropy
end
