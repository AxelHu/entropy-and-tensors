import SimilarityDimension.Center

/-! Haar-averaging the displacement of a centered function; a Poincare bound from a priced net. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module Filter Topology Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {K : Subgroup (Spin E)} {X Y : Op E} {t : ℝ}

variable {H : Subgroup (Spin E)} {r : ℝ}

open MeasureTheory Real
variable {u v : Spin E} {f g : Spin E → ℝ} {B δ L : ℝ}

variable [CompactSpace H]


lemma Centered.cost (hc : Centered K H f) (hf : Continuous f)
    (h : ∀ u ∈ H, energy (wave f u) ≤ B) : energy f ≤ B := by
  let F (u : H) (x : Spin E) := (wave f u.val x)^2
  have hi : Integrable (Function.uncurry F) ((uniformHaar H).prod (area E)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    unfold Function.uncurry F wave; fun_prop
  have h1 : (∫ u, ∫ x, F u x ∂area E ∂uniformHaar H) ≤ B := by
    refine (integral_mono hi.integral_prod_left (integrable_const B)
      (fun u => h _ u.property)).trans ?_
    simp
  rw [integral_integral_swap hi] at h1
  refine le_trans ?_ h1
  unfold energy
  refine integral_mono (haar_integrable (hf.pow 2)) hi.integral_prod_right fun x => ?_
  have he : (∫ u : H, f (u.val*x) ∂uniformHaar H) = 0 := by
    simpa using hc _ K.one_mem x
  change (f x)^2 ≤ ∫ u : H, (f (u.val*x)-f x)^2 ∂uniformHaar H
  simp_rw [sub_sq]
  rw [integral_add (haar_integrable (by fun_prop)) (integrable_const _),
    integral_sub (haar_integrable (by fun_prop)) (haar_integrable (by fun_prop)),
    integral_mul_const,integral_const_mul,he]
  simp only [integral_const,probReal_univ,one_smul,mul_zero,zero_mul,sub_zero]
  exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)

variable {S : Set (Spin E)}

lemma Centered.net (hc : Centered K H f) (hn : Net H S B δ)
    (hb : 0 ≤ B) (hd : 0 ≤ δ) (hl : StepLip L f) (hL : 0 ≤ L) {Z : ℝ}
    (hZ : 0 ≤ Z) (he : ∀ g ∈ S, energy (wave f g) ≤ Z) :
    energy f ≤ 2*(B^2*Z)+2*(L*δ)^2 :=
  hc.cost hl.cont (fun _ hu => hn.wave hb hd hl hL hZ he hu)

end SimilarityDimension
