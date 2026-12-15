import PlanarStar.Coercive

/-! Interpolation with the larger four-point Gram matrix. -/
open Real Finset
noncomputable section
namespace PlanarStar
open Panel
set_option maxHeartbeats 680000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def potential (x a : ι → ℝ) (t : ℝ) := ∑ i, a i * K t (x i)

lemma gram_potential (x a : ι → ℝ) : gram K x a = ∑ i, a i * potential x a (x i) := by
  simp only [gram,potential,mul_sum,mul_assoc]

lemma joint_K (x a : ι → ℝ) (y b : κ → ℝ) :
    0 ≤ gram K x a - 2*(∑ i, b i * potential x a (y i)) + gram K y b := by
  have hp := gram_K_nonneg (Sum.elim x y) (Sum.elim a (-b))
  have hcross : (∑ i, ∑ j, a i * b j * K (x i) (y j)) =
       ∑ j, ∑ i, b j * a i * K (y j) (x i) := by
    rw [sum_comm]
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro i _
    rw [K_comm,mul_comm (a i)]
  simp only [gram,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,
    mul_neg,neg_mul,sum_neg_distrib,sum_add_distrib,hcross] at hp
  have he : (∑ j, b j * potential x a (y j)) =
      ∑ j, ∑ i, b j*a i*K (y j) (x i) := by simp only [potential,mul_sum,mul_assoc]
  rw [he,gram,gram]
  linarith

lemma scene_eval (a b c : ℝ) (d : Vec 4) :
    gram G (angles a b c) d = ∑ i, d i*(scene a b c).eval d i := by
  simp only [gram,Scene.eval,mul_sum]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  change _ = d i*(G (angles a b c i) (angles a b c j)*d j)
  ring

lemma Inside.interpolate {u v w : ℝ} (h : Inside u v w) (x a : ι → ℝ) :
    ∃ d : Vec 4, (∀ i,(scene u v w).eval d i = potential x a (angles u v w i)) ∧
      (∑ i,d i*(scene u v w).eval d i) ≤ gram K x a := by
  let S := scene u v w
  let f : Vec 4 →ₗ[ℝ] Vec 4 := Matrix.mulVecLin S.K
  have hin : Function.Injective f := by
    intro d e he
    have h₀ : f (d-e) = 0 := by rw [map_sub,he,sub_self]
    by_contra hne
    have hpos := gram_G_pos (angles u v w) (d-e) h.light (sub_ne_zero.mpr hne)
    rw [scene_eval] at hpos
    have h₁ : S.eval (d-e) = 0 := h₀
    change 0 < ∑ i, (d-e) i * S.eval (d-e) i at hpos
    simp [h₁] at hpos
  obtain ⟨d,hd⟩ := LinearMap.surjective_of_injective hin (fun i => potential x a (angles u v w i))
  have hval (i) : S.eval d i = potential x a (angles u v w i) := congrFun hd i
  refine ⟨d,hval,?_⟩
  have h₁ := joint_K x a (angles u v w) d
  have h₂ := gram_K_le_G (angles u v w) d
  rw [scene_eval] at h₂
  simp only [show scene u v w = S from rfl,hval] at h₂ ⊢
  linarith

end PlanarStar
