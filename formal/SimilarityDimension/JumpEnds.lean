import SimilarityDimension.Pose

/-! A common earlier history, and the single extra terminal letter of the stopping rule. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Real
variable {k : ℕ} {t K : ℝ}

variable {x y : W A n} {c C δ η : ℝ}

lemma jump_past (u : W A m) (h : (D.pose x).Jump (D.pose y) D.radius t c C δ) :
    (D.pose (cat (u,x))).Jump (D.pose (cat (u,y))) D.radius t c C δ := by
  simp only [Pose.Jump,pose] at h ⊢
  simp only [L_cat,O_cat,P_cat,h.1,add_sub_add_left_eq_sub,mul_apply,
    ←map_sub,LinearIsometryEquiv.norm_map,true_and]
  exact h.2

lemma position_end (u : W A k) :
    D.P (cat (x,u)) = (D.L u)⁻¹ • (D.P x + D.O x (D.B u)) := by
  rw [P_cat]
  change (D.L u)⁻¹ • D.P x + D.O x ((D.L u)⁻¹ • D.B u) = _
  rw [map_smul,smul_add]

lemma jump_end (u : W A 1) (h₁ : δ ≤ c/2) (h₂ : δ ≤ η)
    (h : (D.pose x).Jump (D.pose y) D.radius t c C δ) :
    (D.pose (cat (x,u))).Jump (D.pose (cat (y,u))) D.radius t (c/2)
      (exp D.high*(C+c/2)) η := by
  simp only [Pose.Jump,pose] at h ⊢
  obtain ⟨hl,hc',hC,ho⟩ := h
  refine ⟨by simp [L_cat,hl],?_,?_,?_⟩
  · rw [D.position_end,D.position_end,←smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (D.Lpos _)),mul_left_comm]
    have hb := mul_le_mul_of_nonneg_left
      (norm_sub_le (D.P x + D.O x (D.B u) - (D.P y + D.O y (D.B u)))
        (D.O x (D.B u) - D.O y (D.B u))) (exp_pos t).le
    rw [show (D.P x + D.O x (D.B u) - (D.P y + D.O y (D.B u))) -
      (D.O x (D.B u) - D.O y (D.B u)) = D.P x - D.P y by abel,mul_add] at hb
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity)
      ((one_le_inv₀ (D.Lpos u)).mpr (D.Lone u)))
    linarith [ho _ (D.Bcap u)]
  · rw [D.position_end,D.position_end,←smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (D.Lpos _)),mul_left_comm,←D.exp_ell]
    apply mul_le_mul (exp_le_exp.mpr (by simpa using D.le_high u)) _ (by positivity) (by positivity)
    rw [show D.P x + D.O x (D.B u) - (D.P y + D.O y (D.B u)) =
      (D.P x-D.P y)+(D.O x (D.B u) - D.O y (D.B u)) by abel]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (exp_pos _).le).trans
      (by rw [mul_add]; linarith [ho _ (D.Bcap u)])
  intro z hz
  rw [O_cat,O_cat,mul_apply,mul_apply]
  exact (ho (D.O u z) (by simpa using hz)).trans h₂

end SIFS

end SimilarityDimension
