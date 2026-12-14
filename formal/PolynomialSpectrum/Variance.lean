import PolynomialSpectrum.Difference

/-! A deterministic square-error sampler, including the complex case. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

lemma take_le (f : X → ℝ) : ∃ x, f x ≤ 𝔼 x, f x := by
  obtain ⟨x,_,h⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨x,Finset.le_expect Finset.univ_nonempty h⟩

lemma mean_square (f : X → ℂ) (z : ℂ) (h : (𝔼 x, f x) = 0) (hb : ∀ x, ‖f x‖ ≤ 2) :
    (𝔼 x, ‖f x + z‖^2) ≤ 4 + ‖z‖^2 := by
  have hi : (𝔼 x, inner ℝ z (f x)) = 0 := by
    let L := (innerₗ ℂ z).restrictScalars ℚ≥0
    change (𝔼 x, L (f x)) = 0
    rw [←map_expect,h,map_zero]
  simp_rw [add_comm (f _) z,norm_add_sq_real]
  rw [Finset.expect_add_distrib,Finset.expect_add_distrib,←Finset.mul_expect,
    hi,Fintype.expect_const,mul_zero,add_zero,add_comm]
  exact add_le_add_left (Finset.expect_le Finset.univ_nonempty
    (fun x _ => by nlinarith [hb x,norm_nonneg (f x)])) _

lemma sampler (f : X → Y → ℂ) (h : ∀ y, (𝔼 x, f x y) = 0)
    (hb : ∀ x y, ‖f x y‖ ≤ 2) (k : ℕ) :
    ∃ t : Fin k → X, (𝔼 y, ‖∑ i, f (t i) y‖^2) ≤ 4 * (k:ℝ) := by
  induction k with
  | zero => exact ⟨fun i => i.elim0, by simp⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih
    let z (y : Y) := ∑ i, f (u i) y
    obtain ⟨x,hx⟩ := take_le (fun x => 𝔼 y, ‖f x y + z y‖^2)
    rw [Finset.expect_comm] at hx
    refine ⟨Fin.cons x u,?_⟩
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    refine hx.trans ((Finset.expect_le_expect (fun y _ =>
      mean_square _ (z y) (h y) (fun x => hb x y))).trans ?_)
    rw [Finset.expect_add_distrib,Fintype.expect_const,Nat.cast_succ]
    unfold z
    linarith

end PolynomialSpectrum
