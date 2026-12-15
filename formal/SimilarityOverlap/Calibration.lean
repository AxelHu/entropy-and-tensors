import SimilarityOverlap.Band

/-! Admissible bands exist for every digit size and every positive decay rate. -/
noncomputable section
namespace SimilarityOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

namespace Band

/-- Choose a once and then keep a, δ, u, t and the lower threshold fixed
as the upper threshold grows. This is the order used in the application. -/
theorem calibration {δ t : ℝ} (hd : 0 < δ) (ht : 0 < t)
    {a : ℕ} (h : δ ≤ t * a) :
    ∃ u : ℝ, 0 < u ∧ ∃ M : ℕ, ∀ lo hi : ℕ, M ≤ lo → lo ≤ hi →
      ∃ B : Band, B.δ = δ ∧ B.t = t ∧ B.u = u ∧ B.a = a ∧ B.lo = lo ∧ B.hi = hi := by
  have hap : (0:ℝ) < a := pos_of_mul_pos_right (hd.trans_le h) ht.le
  let u := δ / (4*a)
  have hu : 0 < u := by unfold u; positivity
  have he : 4*u*a = δ := by unfold u; field_simp
  have hg : u ≤ t := by
    refine le_of_mul_le_mul_right ?_ hap
    linarith
  have hd' := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  obtain ⟨M₁,h₁⟩ := exists_nat_gt (1/δ)
  obtain ⟨M₂,h₂⟩ := exists_nat_gt (32/u)
  obtain ⟨M₃,h₃⟩ := exists_nat_gt ((16/(1-Real.exp (-t)))/t)
  refine ⟨u,hu,2+M₁+M₂+M₃,?_⟩
  intro lo hi hlo ho
  have ha : 1 ≤ a := by exact_mod_cast (show 0 < a by exact_mod_cast hap)
  have hl : lo ≤ a*lo := Nat.le_mul_of_pos_left lo ha
  have hf : 1 ≤ δ * hi := by
    rw [mul_comm,←div_le_iff₀ hd]
    exact h₁.le.trans (Nat.cast_le.mpr (by omega))
  have hlong : 32 ≤ u * (a * lo : ℕ) := by
    rw [mul_comm,←div_le_iff₀ hu]
    exact h₂.le.trans (Nat.cast_le.mpr (by omega))
  have hdec : Real.exp (-((a * lo - 1 : ℕ) : ℝ) * t) ≤ (1 - Real.exp (-t))/16 := by
    have hx : 16 / (1-Real.exp (-t)) ≤ ((a*lo-1 : ℕ):ℝ) * t := by
      rw [←div_le_iff₀ ht]
      exact h₃.le.trans (Nat.cast_le.mpr (by omega))
    rw [neg_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _),mul_comm, ←mul_div_assoc,
      le_div_iff₀ (by norm_num : (0:ℝ) < 16), one_mul]
    have hy := hx.trans (show ((a*lo-1 : ℕ):ℝ) * t ≤ Real.exp (((a*lo-1 : ℕ):ℝ)*t)
       by linarith [Real.add_one_le_exp (((a*lo-1 : ℕ):ℝ)*t)])
    rwa [div_le_iff₀ hd'] at hy
  exact ⟨⟨a,lo,hi,δ,u,t,hd,hu,by omega,ho,hf,hg,he.le,h,hlong,hdec⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem moment_threshold {t : ℝ} (ht : 0 < t) (b : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ b * Real.exp (-A/2) ≤ t := by
  let A := 2 * (1 + b/t)
  have hp : 0 ≤ (b:ℝ)/t := by positivity
  refine ⟨A,by unfold A; linarith,?_⟩
  rw [neg_div,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm,
    ←div_le_iff₀ ht]
  have hh : (b:ℝ)/t ≤ A/2 := by unfold A; linarith
  exact hh.trans (by linarith [Real.add_one_le_exp (A/2)])

end Band

end SimilarityOverlap
