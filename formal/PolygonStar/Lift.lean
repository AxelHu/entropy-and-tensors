import PolygonStar.ContactChart

/-! Contact interpolation uses three independent directions. -/
open Real Finset PlanarStar
open PlanarStar.Panel (Vec)
noncomputable section
namespace PolygonStar.Contact
set_option maxHeartbeats 920000
variable {ι : Type} [Fintype ι]

def kernel (t d : Fin 3 → ℝ) (i : Fin 3) :=
  ∑ j : Fin 3, G (t i) (t j)*d j

lemma gram_eq (t d : Fin 3 → ℝ) :
    gram G t d = ∑ i, d i*kernel t d i := by
  simp only [gram,kernel,mul_sum]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  ring

lemma lift {t : Fin 3 → ℝ} (h : ∀ i j, i ≠ j → 0 < chord (t i) (t j))
    (x a : ι → ℝ) :
    ∃ d : Vec 3, (∀ i, kernel t d i = potential x a (t i)) ∧ gram G t d ≤ gram K x a := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => G (t i) (t j)
  let f : Vec 3 →ₗ[ℝ] Vec 3 := Matrix.mulVecLin M
  have hin : Function.Injective f := by
    intro d e he
    have h₀ : f (d-e) = 0 := by rw [map_sub,he,sub_self]
    by_contra hne
    have hpos := gram_G_pos t (d-e) h (sub_ne_zero.mpr hne)
    rw [gram_eq] at hpos
    have h₁ : kernel t (d-e) = 0 := h₀
    simp [h₁] at hpos
  obtain ⟨d,hd⟩ := LinearMap.surjective_of_injective hin (fun i => potential x a (t i))
  have hval (i) : kernel t d i = potential x a (t i) := congrFun hd i
  refine ⟨d,hval,?_⟩
  have h₁ := joint_K x a t d
  have h₂ := gram_K_le_G t d
  rw [gram_eq] at h₂ ⊢
  simp only [hval] at h₂ ⊢
  linarith
end PolygonStar.Contact
