import SimilarityDimension.Twirl

/-! The centralizer of the tangent algebra is exactly the centralizer of one small neighborhood, uniformly over matrices. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module Filter Topology Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {K : Subgroup (Spin E)} {X Y : Op E} {t : ℝ}

def Central (K : Subgroup (Spin E)) (Y : Op E) :=
  ∀ X : Op E, Jet K X → X*Y=Y*X

lemma local_central (hc : IsClosed (K : Set (Spin E))) :
    ∃ r : ℝ, 0 < r ∧ ∀ g ∈ K, ‖depart g‖ ≤ r → ∀ Y : Op E, Central K Y → twirl g Y = Y := by
  obtain ⟨δ,hδ,hh⟩ := short_directions K (ε:=1/4) (by norm_num)
  refine ⟨min δ (1/4), by positivity, fun g hg hle Y hy => ?_⟩
  let F := (K : Set (Spin E)) ∩ {u | twirl u Y = twirl g Y}
  have hf : IsCompact F := hc.isCompact.inter_right (isClosed_eq (twirl_cont Y) continuous_const)
  obtain ⟨u,hu,hm⟩ := hf.exists_isMinOn (f:=fun u => ‖depart u‖) ⟨g,hg,rfl⟩ depart_cont.norm.continuousOn
  have hb : ‖depart u‖ ≤ min δ (1/4) := le_trans (hm (show g ∈ F from ⟨hg,rfl⟩)) hle
  suffices h : u = 1 by rw [←hu.2,h,twirl_one]
  obtain ⟨X,hx,hl,he⟩ := hh u hu.1 (hb.trans (min_le_left _ _))
  obtain ⟨v,hv,ha,hv'⟩ := hx.path hc (norm_nonneg (depart u))
  have hvy : twirl v⁻¹ Y = Y := by
    have ht := (twirl_fixed v Y).mpr (hv' Y (hy _ hx))
    have hh := twirl_mul v⁻¹ v Y
    rw [inv_mul_cancel,twirl_one,ht] at hh
    exact hh.symm
  have hu' : u*v⁻¹ ∈ F := ⟨K.mul_mem hu.1 (K.inv_mem hv),by
    rw [Set.mem_setOf,twirl_mul,hvy];exact hu.2⟩
  have hd : ‖depart u‖ ≤ ‖depart u-depart v‖ := by
    rw [depart_sub,←spin_dist,←spin_dist_right v⁻¹ u v,mul_inv_cancel,←depart_norm]
    exact hm hu'
  rw [←dist_eq_zero,←depart_norm]
  have h1 := (norm_sub_le_norm_sub_add_norm_sub (depart u)
    (‖depart u‖ • X) (depart v))
  rw [norm_sub_rev (‖depart u‖ • X) (depart v)] at h1
  have h2 := pow_le_pow_left₀ (mul_nonneg (norm_nonneg (depart u)) (norm_nonneg X))
    (mul_le_of_le_one_right (norm_nonneg _) hl) 2
  have h3 := mul_le_mul_of_nonneg_left (hb.trans (min_le_right _ _)) (norm_nonneg (depart u))
  linarith only [hd,h1,h2,h3,he,ha,norm_nonneg (depart u)]

omit [FiniteDimensional ℝ E] in
lemma central_of_small {r : ℝ} (hr : 0 < r)
    (h : ∀ g ∈ K, ‖depart g‖ ≤ r → twirl g Y = Y) : Central K Y := by
  intro X hx
  rw [←sub_eq_zero,←norm_eq_zero]
  by_contra hb
  have hh := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hb)
  let e := min (min 1 (r/(1+‖X‖))) (‖X*Y-Y*X‖/(2*‖Y‖+1))
  have hp : 0 < e := by unfold e; positivity
  obtain ⟨g,s,hg,hs,hl,he⟩ := hx e hp
  have heu := (min_le_left (min 1 (r/(1+‖X‖))) (‖X*Y-Y*X‖/(2*‖Y‖+1)))
  have hd : ‖depart g‖ ≤ r := by
    refine (retract g s X hs.le).trans ?_
    have he1 := mul_le_of_le_one_right hs.le (heu.trans (min_le_left _ _))
    have he2 := (le_div_iff₀ (by positivity)).mp (hl.trans (heu.trans (min_le_right _ _)))
    linarith only [he,he1,he2]
  have hx' := (twirl_fixed g Y).mp (h g hg hd)
  have hf : (depart g-s • X)*Y-Y*(depart g-s • X) = -(s • (X*Y-Y*X)) := by
    simp only [depart,sub_mul,mul_sub,hx',mul_one,one_mul,smul_mul_assoc,mul_smul_comm,smul_sub]
    abel
  have hi := (norm_sub_le ((depart g-s • X)*Y) (Y*(depart g-s • X))).trans
    (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  rw [hf,norm_neg,norm_smul,Real.norm_of_nonneg hs.le] at hi
  have he3 : e*(2*‖Y‖+1) ≤ ‖X*Y-Y*X‖ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  linarith only [hi,mul_le_mul_of_nonneg_right he (norm_nonneg Y),
    mul_le_mul_of_nonneg_left he3 hs.le,mul_pos hs hp]

end SimilarityDimension
