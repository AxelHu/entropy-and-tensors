import SimilarityDimension.Tangent

/-! All sufficiently short displacements are uniformly nearly tangent. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module Filter Topology Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {K : Subgroup (Spin E)} {X Y : Op E} {t : ℝ}

def approxDir (K : Subgroup (Spin E)) (ε : ℝ) (g : Spin E) :=
  ∃ X : Op E, Jet K X ∧ ‖X‖ ≤ 1 ∧
    ‖depart g - ‖depart g‖ • X‖ ≤ ‖depart g‖ * ε

omit [FiniteDimensional ℝ E] in
lemma approxDir_of_near {ε : ℝ} {g : Spin E} (hx : Jet K X)
    (hn : ‖X‖ ≤ 1) (he : dist (‖depart g‖⁻¹ • depart g) X ≤ ε)
    (hg : 0 < ‖depart g‖) : approxDir K ε g := by
  refine ⟨X,hx,hn,?_⟩
  rw [dist_eq_norm] at he
  have ht := mul_le_mul_of_nonneg_left he hg.le
  rw [←Real.norm_of_nonneg hg.le,←norm_smul,smul_sub] at ht
  simpa only [smul_inv_smul₀ hg.ne', Real.norm_of_nonneg hg.le] using ht

lemma short_directions (K : Subgroup (Spin E)) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g ∈ K, ‖depart g‖ ≤ δ → approxDir K ε g := by
  by_contra! h
  let a (n : ℕ) := 1/((n:ℝ)+1)
  choose g hg hgn hb using fun n => h (a n) (by unfold a;positivity)
  have hp (n : ℕ) : 0 < ‖depart (g n)‖ := by
    by_contra! hz
    have he := (norm_nonneg _).antisymm hz
    exact hb n ⟨0,jet_of_curve (C:=0) fun t _ _ => ⟨1,K.one_mem,by simp⟩,by simp,
      by rw [←he];simp [←he]⟩
  let p (n : ℕ) := ‖depart (g n)‖⁻¹ • depart (g n)
  have hm (n : ℕ) : p n ∈ sphere (0:Op E) 1 := by
    rw [mem_sphere,dist_zero_right]
    simp only [p,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hp n).le),
      inv_mul_cancel₀ (hp n).ne']
  obtain ⟨X,hx,φ,hφ,hl⟩ := (isCompact_sphere _ _).tendsto_subseq (x:=p) hm
  rw [mem_sphere,dist_zero_right] at hx
  have hX : Jet K X := by
    intro u hu
    have ha : Tendsto (a ∘ φ) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    obtain ⟨n,h1,h2⟩ := ((ha.eventually (gt_mem_nhds hu)).and
      (hl.eventually (ball_mem_nhds X hu))).exists
    refine ⟨g (φ n),‖depart (g (φ n))‖,hg _,hp _,(hgn _).trans h1.le,?_⟩
    have hd := (mem_ball.mp h2).le
    rw [dist_eq_norm] at hd
    have ht := mul_le_mul_of_nonneg_left hd (hp (φ n)).le
    rw [←Real.norm_of_nonneg (hp (φ n)).le,←norm_smul,smul_sub] at ht
    simpa only [Function.comp_apply,p,smul_inv_smul₀ (hp (φ n)).ne',
      Real.norm_of_nonneg (hp (φ n)).le] using ht
  obtain ⟨n,he'⟩ := (hl.eventually (ball_mem_nhds X he)).exists
  exact hb (φ n) (approxDir_of_near hX hx.le (mem_ball.mp he').le (hp _))

end SimilarityDimension
