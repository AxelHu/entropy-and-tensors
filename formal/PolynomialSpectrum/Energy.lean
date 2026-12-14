import PolynomialSpectrum.Difference

/-! The energy of a conditional phase is an unconditional bias. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {X Y A : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
  [AddCommGroup A] [Finite A]

omit [AddCommGroup Y] in
lemma conj_expect (f : Y → ℂ) :
    starRingEnd ℂ (𝔼 y, f y) = 𝔼 y, starRingEnd ℂ (f y) := by
  simp [Fintype.expect_eq_sum_div_card]

def pairDiff (P : X × Y → A) (v : X × Y × Y) := P (v.1,v.2.1) - P (v.1,v.2.2)

omit [Fintype X] [Fintype Y] [Finite A] in
lemma Poly.pairDiff {d : ℕ} {P : X × Y → A} (h : Poly d P) :
    Poly d (pairDiff P) :=
  (h.pull (packHom (fun v : X × Y × Y => (v.1,v.2.1)) (fun _ _ => rfl))).sub
    (h.pull (packHom (fun v : X × Y × Y => (v.1,v.2.2)) (fun _ _ => rfl)))

omit [AddCommGroup X] [AddCommGroup Y] in
lemma energy (P : X × Y → A) (χ : AddChar A ℂ) :
    bias χ (pairDiff P) = 𝔼 x, ‖𝔼 y, χ (P (x,y))‖ ^ 2 := by
  have he : mean χ (pairDiff P) = ((𝔼 x, ‖𝔼 y, χ (P (x,y))‖ ^ 2 : ℝ) : ℂ) := by
    rw [mean,prod_mean]
    have h (g : X → ℝ) : ((𝔼 x, g x : ℝ) : ℂ) = 𝔼 x, (g x : ℂ) := by
      simp [Fintype.expect_eq_sum_div_card]
    rw [h]
    apply Finset.expect_congr rfl
    intro x _
    rw [prod_mean,←Complex.normSq_eq_norm_sq,←Complex.mul_conj,conj_expect]
    simp only [pairDiff,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj,
      Fintype.expect_mul_expect]
  rw [bias,he,Complex.norm_real,Real.norm_of_nonneg]
  exact Finset.expect_nonneg fun _ _ => sq_nonneg _

omit [AddCommGroup X] in
lemma mean_sq_bound [Nonempty X] (f : X → ℝ) : (𝔼 x, f x)^2 ≤ 𝔼 x, (f x)^2 := by
  let a := 𝔼 x, f x
  have h := Finset.expect_nonneg (s:=Finset.univ)
    (f:=fun x => (f x-a)^2) (fun _ _ => sq_nonneg _)
  simp only [sub_sq,Finset.expect_add_distrib,Finset.expect_sub_distrib,
    ←Finset.expect_mul,←Finset.mul_expect,Fintype.expect_const] at h
  unfold a at h
  nlinarith

end PolynomialSpectrum
