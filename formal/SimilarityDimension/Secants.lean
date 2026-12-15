import SimilarityDimension.CentralDirections

/-! Equivalent sequential form of a tangent and stability under taking group differences. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module Filter Topology Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {K : Subgroup (Spin E)} {X Y : Op E} {t : ℝ}

omit [FiniteDimensional ℝ E] in
lemma Jet.secants (h : Jet K X) : ∃ (u : ℕ → Spin E) (a : ℕ → ℝ) (Z : ℕ → Op E),
    (∀ n, u n ∈ K) ∧ (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧ Tendsto Z atTop (𝓝 X) ∧
    ∀ n, mat (u n) = 1 + a n • Z n := by
  let ε (n : ℕ) := 1/((n:ℝ)+1)
  have hz : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose u a hu ha hb hd using fun n => h (ε n) (by unfold ε;positivity)
  let Z (n : ℕ) := (a n)⁻¹ • depart (u n)
  refine ⟨u,a,Z,hu,ha,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun n => (ha n).le) hb,?_,fun n => ?_⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun _ => dist_nonneg) fun n => ?_
    have he : depart (u n) - a n • X = a n • (Z n-X) := by
      unfold Z
      rw [smul_sub,smul_inv_smul₀ (ha n).ne']
    have hi := hd n
    rw [he,norm_smul,Real.norm_of_nonneg (ha n).le] at hi
    rw [dist_eq_norm]
    exact le_of_mul_le_mul_left hi (ha n)
  · unfold Z
    rw [smul_inv_smul₀ (ha n).ne',depart];abel

omit [FiniteDimensional ℝ E] in
lemma jet_of_secants (u : ℕ → Spin E) (a : ℕ → ℝ) (Z : ℕ → Op E)
    (hu : ∀ n, u n ∈ K) (ha : ∀ n, 0 < a n) (hb : Tendsto a atTop (𝓝 0))
    (hd : Tendsto Z atTop (𝓝 X)) (he : ∀ n, mat (u n) = 1 + a n • Z n) :
    Jet K X := by
  intro ε hε
  obtain ⟨n,h1,h2⟩ := ((hb.eventually (gt_mem_nhds hε)).and
    (hd.eventually (ball_mem_nhds X hε))).exists
  refine ⟨u n,a n,hu n,ha n,h1.le,?_⟩
  rw [depart,he,add_sub_cancel_left,←smul_sub,norm_smul,
    Real.norm_of_nonneg (ha n).le,←dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (mem_ball.mp h2).le (ha n).le

omit [FiniteDimensional ℝ E] in
lemma Jet.difference (h : Jet K X) {L : Subgroup (Spin E)} {g : Spin E}
    (he : ∀ u ∈ K, g*u*g⁻¹*u⁻¹ ∈ L) : Jet L (SimilarityDimension.twirl g X-X) := by
  obtain ⟨u,a,Z,hu,ha,hb,hd,hh⟩ := h.secants
  have hl : Tendsto u atTop (𝓝 1) := by
    apply mat_isometry.isEmbedding.tendsto_nhds_iff.mpr
    have he' := (hb.smul hd).const_add (1 : Op E)
    simpa [Function.comp_def,hh] using he'
  refine jet_of_secants (fun n => g*u n*g⁻¹*(u n)⁻¹) a
    (fun n => (SimilarityDimension.twirl g (Z n)-Z n)*mat (u n)⁻¹) (fun n => he _ (hu n)) ha hb ?_ ?_
  · have hn := (((SimilarityDimension.twirl g).continuous.continuousAt.tendsto.comp hd).sub hd).mul
      (mat_cont.continuousAt.tendsto.comp hl.inv)
    simpa only [inv_one,mat_one,mul_one,Function.comp_def] using hn
  intro n
  have ht := twirl_depart g (u n)
  rw [depart,hh,add_sub_cancel_left,map_smul,depart] at ht
  rw [mat_mul,←smul_mul_assoc,smul_sub,ht,
    show a n • Z n = mat (u n)-1 by rw [hh,add_sub_cancel_left]]
  rw [sub_sub_sub_cancel_right,sub_mul,mat_invmat];abel

end SimilarityDimension
