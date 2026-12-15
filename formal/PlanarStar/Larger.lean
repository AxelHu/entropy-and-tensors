import PlanarStar.Strict

open Real Finset
noncomputable section
namespace PlanarStar
set_option maxHeartbeats 680000
variable {ι : Type} [Fintype ι]

lemma gram_constant (x a : ι → ℝ) (c : ℝ) :
    gram (fun _ _ => c) x a = c*(∑ i, a i)^2 := by
  unfold gram
  rw [sq,sum_mul_sum]
  simp only [mul_sum]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  ring

lemma gram_decomp (x a : ι → ℝ) :
    gram G x a = (7*π/22)*gram K x a + 2*(1-7*π/22)*gram base x a+
      (H-L-2*(1-7*π/22))*(∑ i, a i)^2 := by
  have he : G = fun u v => 1*((7*π/22)*K u v+2*(1-7*π/22)*base u v)+
      (H-L-2*(1-7*π/22))*(1:ℝ) := by
    ext u v
    unfold G L K C base
    field_simp
    ring
  rw [he,gram_linear (fun u v => (7*π/22)*K u v+2*(1-7*π/22)*base u v) (fun _ _ => 1),
    gram_linear,gram_constant,one_mul,one_mul]

lemma gram_G_pos (x a : ι → ℝ) (hx : ∀ i j, i ≠ j → 0 < chord (x i) (x j))
    (ha : a ≠ 0) : 0 < gram G x a := by
  have h1 : 0 < 1-7*π/22 := by linarith [pi_lt_d4]
  have h2 : 0 ≤ H-L-2*(1-7*π/22) := by unfold H L; linarith [pi_gt_d4]
  have h3 := gram_K_nonneg x a
  have h4 := base_strict x a hx ha
  rw [gram_decomp]
  positivity

lemma gram_K_le_G (x a : ι → ℝ) : gram K x a ≤ gram G x a := by
  have he : G = fun u v => 1*K u v+1*((H-C)*1+(2*C/3-28/33)*cos (u-v)) := by
    ext u v; unfold K G H; ring
  have hg : 0 ≤ gram (fun u v => cos (u-v)) x a := (schur_cos x).positive a
  rw [he,gram_linear K (fun u v => (H-C)*1+(2*C/3-28/33)*cos (u-v)),
    gram_linear (fun _ _ => 1) (fun u v => cos (u-v)),gram_constant,one_mul,one_mul,one_mul]
  have h1 : 0 < H-C := sub_pos.mpr C_lt_H
  have h2 : 0 < 2*C/3-28/33 := by have hm := L_lt_C; unfold L at hm; linarith
  exact le_add_of_nonneg_right (by positivity)

end PlanarStar
