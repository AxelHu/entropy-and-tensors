import StarRatio.Moments

/-! Effective decay of the centered even moment. -/
open MeasureTheory Metric Module Filter Topology Finset
open scoped RealInnerProductSpace
noncomputable section
namespace StarRatio
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
set_option maxHeartbeats 950000

lemma bern_step (D : ℕ) {u : ℝ} (hu : 0 < u) (h : D ≤ u) :
    (u+2)^D*(u-D)^2 ≤ u^D*u^2 := by
  have h1 : -2 ≤ -1/(u+1) := by rw [le_div_iff₀ (by positivity)];linarith
  have h2 := one_add_mul_le_pow h1 D
  have h3 : (u-D)/u ≤ (u/(u+1))^D := by
    rw [show u/(u+1)=1+ -1/(u+1) by field_simp;ring]
    refine le_trans ?_ h2
    field_simp
    linarith
  have h4 := pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr h) hu.le) h3 2
  have h5 : u^2/(u+1)^2 ≤ u/(u+2) := by
    field_simp
    linarith
  rw [←pow_mul,mul_comm D, pow_mul,div_pow u (u+1)] at h4
  have h6 := h4.trans (pow_le_pow_left₀ (by positivity) h5 D)
  rw [div_pow,div_pow,div_le_div_iff₀ (by positivity) (by positivity),mul_comm] at h6
  exact h6

variable (E)
lemma moment_decay (D : ℕ) (hd : finrank ℝ E=D+1) (n : ℕ) :
    (((2:ℝ)*n+(D+1))/(D+1))^D * (mom E (2*n))^2 ≤ 1 := by
  induction n with
  | zero => simp [mom_zero,div_self (by positivity : (D:ℝ)+1≠0)]
  | succ n ih =>
    have h := mom_rec E (2*n)
    rw [hd] at h
    push_cast at h
    let u := (2:ℝ)*n+(D+1)
    have hu : 0<u := by unfold u;positivity
    have he : u*mom E (2*(n+1))=(u-D)*mom E (2*n) := by
      rw [Nat.mul_succ]
      unfold u
      linarith only [h]
    have hb := bern_step D hu (by unfold u;linarith)
    rw [Nat.cast_succ, show (2:ℝ)*(n+1)+(D+1)=u+2 by unfold u;ring]
    calc
      _ = ((u+2)^D*(u-D)^2/(u^2*(D+1)^D))*(mom E (2*n))^2 := by
        rw [show mom E (2*(n+1))=(u-D)*mom E (2*n)/u from
          (eq_div_iff hu.ne').mpr (by rw [mul_comm]; exact he)]
        rw [div_pow];field_simp
      _ ≤ (u^D*u^2/(u^2*(D+1)^D))*(mom E (2*n))^2 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hb (by positivity)) (sq_nonneg _)
      _ = (u/(D+1))^D*(mom E (2*n))^2 := by rw [div_pow];field_simp
      _ ≤ 1 := ih

lemma moment_small {D L N n : ℕ} (hd : finrank ℝ E=D+1)
    (hl : 2*N ≤ L^D) (hn : (D+1)*L^2 ≤ 2*n) :
    (2:ℝ)*N*mom E (2*n) ≤ 1 := by
  have ha : (2:ℝ)*N ≤ (L:ℝ)^D := by exact_mod_cast hl
  have hb : ((D:ℝ)+1)*L^2 ≤ (2:ℝ)*n := by exact_mod_cast hn
  have hc : (L:ℝ)^2 ≤ ((2:ℝ)*n+(D+1))/(D+1) := by
    rw [le_div_iff₀ (by positivity)];linarith
  have h := pow_le_pow_left₀ (by positivity) ha 2
  rw [←pow_mul,mul_comm D,pow_mul] at h
  have h2 := (mul_le_mul_of_nonneg_right
    (h.trans (pow_le_pow_left₀ (sq_nonneg _) hc D)) (sq_nonneg (mom E (2*n)))).trans
      (moment_decay E D hd n)
  rw [←mul_pow] at h2
  nlinarith

end StarRatio
