import SimilarityDimension.Energy

/-! Propagating generator estimates in the square root of Haar energy. -/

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


def wave (f : Spin E → ℝ) (u : Spin E) (x : Spin E) := f (u*x) - f x

omit [FiniteDimensional ℝ E] in
@[fun_prop] lemma wave_cont (hf : Continuous f) (u : Spin E) : Continuous (wave f u) :=
  (hf.comp (continuous_const.mul continuous_id)).sub hf

def ripple (f : Spin E → ℝ) (u : Spin E) := √(energy (wave f u))

lemma ripple_mul (hf : Continuous f) (u v : Spin E) :
    ripple f (u*v) ≤ ripple f u + ripple f v := by
  have h : wave f (u*v) = (fun x => wave f u (v*x)) + wave f v := by
    funext x; simp only [Pi.add_apply,wave,mul_assoc];ring
  unfold ripple
  rw [h]
  refine (energy_add ((wave_cont hf _).comp (continuous_const.mul continuous_id))
    (wave_cont hf _)).trans ?_
  simp only [Function.comp_def,Pi.mul_apply,id_eq, energy_shift,le_refl]

lemma ripple_inv (f : Spin E → ℝ) (u : Spin E) : ripple f u⁻¹ = ripple f u := by
  unfold ripple
  rw [←energy_shift (wave f u⁻¹) u]
  congr 1
  unfold energy
  simp only [wave,inv_mul_cancel_left]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

variable {S : Set (Spin E)}

theorem Price.ripple (hp : Price S B u) (hf : Continuous f)
    (hb : 0 ≤ B) (he : ∀ g ∈ S, energy (wave f g) ≤ L) :
    SimilarityDimension.ripple f u ≤ B*√L := by
  have h (t : ℝ) (ht : 0 < t) : SimilarityDimension.ripple f u ≤ B*(√L+t) := by
    refine (div_le_iff₀ (by positivity : 0 < √L+t)).mp ?_
    apply hp (fun v => SimilarityDimension.ripple f v / (√L+t))
    refine ⟨?_,fun x y => ?_,fun x => by rw [ripple_inv],fun g hg => ?_⟩
    · simp [SimilarityDimension.ripple,energy,wave]
    · rw [←add_div]
      exact div_le_div_of_nonneg_right (ripple_mul hf _ _) (by positivity)
    apply (div_le_one (by positivity)).mpr
    exact (Real.sqrt_le_sqrt (he _ hg)).trans (le_add_of_nonneg_right ht.le)
  by_contra! hd
  let t := (SimilarityDimension.ripple f u - B*√L)/(B+1)
  have ht : 0 < t := div_pos (by linarith) (by positivity)
  have he' : t*(B+1)=SimilarityDimension.ripple f u - B*√L := by
    unfold t; field_simp
  linarith only [h t ht,he',ht]

def StepLip (L : ℝ) (f : Spin E → ℝ) := ∀ u v, |f u-f v| ≤ L*dist u v

omit [FiniteDimensional ℝ E] in
lemma StepLip.cont (hl : StepLip L f) : Continuous f := by
  refine (LipschitzWith.of_dist_le_mul (K:=⟨max 0 L,le_max_left _ _⟩) ?_).continuous
  intro x y
  rw [Real.dist_eq]
  exact (hl _ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

theorem Net.wave (hn : Net H S B δ) (hb : 0 ≤ B) (hd : 0 ≤ δ)
    (hl : StepLip L f) (hL : 0 ≤ L) {Z : ℝ}
    (hZ : 0 ≤ Z) (he : ∀ g ∈ S, energy (SimilarityDimension.wave f g) ≤ Z) (hu : u ∈ H) :
    energy (SimilarityDimension.wave f u) ≤ 2*(B^2*Z)+2*(L*δ)^2 := by
  obtain ⟨v,_,hp,hv⟩ := hn _ hu
  let w (x : Spin E) := f (u*x)-f (v*x)
  have hw : Continuous w := by have := hl.cont;unfold w;fun_prop
  have hi : √(energy w) ≤ L*δ := by
    refine sqrt_le_iff.mpr ⟨by positivity,energy_bound hw (fun x => ?_)⟩
    exact (hl _ _).trans (mul_le_mul_of_nonneg_left (by rw [spin_dist_right,dist_comm];exact hv) hL)
  have H1 := hp.ripple hl.cont hb he
  have ht := (energy_add hw (wave_cont hl.cont v)).trans (add_le_add hi H1)
  have hq : w + SimilarityDimension.wave f v = SimilarityDimension.wave f u := by
    funext x;simp [w,SimilarityDimension.wave]
  rw [hq] at ht
  have h' := (sqrt_le_iff.mp ht).2
  nlinarith only [h',sq_nonneg (L*δ-B*√Z),congrArg (B^2*·) (sq_sqrt hZ)]

end SimilarityDimension
