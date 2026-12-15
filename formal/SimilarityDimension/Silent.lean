import SimilarityDimension.Heart

/-! The common kernel of the tangent algebra and the subspace on which short rotations commute. -/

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

open Submodule

def silent (H : Subgroup (Spin E)) : Submodule ℝ E where
  carrier := {v | ∀ X : Op E, Jet H X → X v = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun {u v} hu hv X hx => by rw [map_add,hu X hx,hv X hx,add_zero]
  smul_mem' := fun a v hv X hx => by rw [map_smul,hv X hx,smul_zero]

def active (H : Subgroup (Spin E)) := (silent H)ᗮ

omit [FiniteDimensional ℝ E] in
lemma silent_mem {v : E} : v ∈ silent H ↔ ∀ X : Op E, Jet H X → X v = 0 := Iff.rfl

omit [FiniteDimensional ℝ E] in
lemma InvariantUnder.silent_map (h : InvariantUnder K H) {g : Spin E} (hg : g ∈ K)
    {v : E} (hv : v ∈ silent H) : g v ∈ silent H := by
  intro X hx
  have he := hv _ (h.jet (K.inv_mem hg) hx)
  rw [twirl_apply,inv_inv,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    mat_apply,mat_apply,map_eq_zero_iff _ (g⁻¹).injective] at he
  exact he

omit [FiniteDimensional ℝ E] in
lemma InvariantUnder.active_turn (h : InvariantUnder K H) {g : Spin E} (hg : g ∈ K) :
    turn (active H) g = active H := by
  ext v
  rw [turn_mem,active,mem_orthogonal,mem_orthogonal]
  constructor
  · intro hv u hu
    rw [←g.inner_map_map u v]
    exact hv _ (h.silent_map hg hu)
  intro hv u hu
  rw [←(g⁻¹).inner_map_map u (g v),mat_inv_apply]
  exact hv _ (h.silent_map (K.inv_mem hg) hu)

open InnerProductSpace

lemma silence_rank {v : E} (hv : v ∈ silent H) : Central H (rankOne ℝ v v) := by
  intro X hx
  ext z
  have hi := ContinuousLinearMap.adjoint_inner_left X z v
  rw [hx.skew,ContinuousLinearMap.neg_apply,hv _ hx,neg_zero,inner_zero_left] at hi
  change X (inner ℝ v z • v) = inner ℝ v (X z) • v
  rw [map_smul,hv _ hx,←hi,zero_smul,smul_zero]

omit [FiniteDimensional ℝ E] in
lemma fix_rank {g : Spin E} {v : E} (hb : ‖depart g‖ ≤ 1)
    (he : twirl g (rankOne ℝ v v) = rankOne ℝ v v) : g v = v := by
  by_cases hz : v = 0
  · simp [hz]
  have ha := congrArg (fun X : Op E => X v) ((twirl_fixed _ _).mp he)
  change g (inner ℝ v v • v) = inner ℝ v (g v) • v at ha
  rw [map_smul] at ha
  have hd : ‖g v-v‖ ≤ ‖v‖ :=
    ((depart g).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hb)
  have hc := congrArg norm ha
  rw [norm_smul,norm_smul,g.norm_map,Real.norm_of_nonneg (real_inner_self_pos.mpr hz).le,
    Real.norm_eq_abs] at hc
  have hp : 0 ≤ inner ℝ v (g v) := by
    have hh := norm_sub_sq_real (g v) v
    rw [g.norm_map,real_inner_comm v (g v)] at hh
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hd 2]
  rw [abs_of_nonneg hp] at hc
  rw [←mul_right_cancel₀ (norm_ne_zero_iff.mpr hz) hc] at ha
  exact smul_right_injective E (real_inner_self_pos.mpr hz).ne' ha

lemma small_silence (hc : IsClosed (H : Set (Spin E))) :
    ∃ r : ℝ, 0 < r ∧ ∀ g ∈ H, ‖depart g‖ ≤ r → ∀ v ∈ silent H, g v = v := by
  obtain ⟨r,hr,hh⟩ := local_central hc
  exact ⟨min 1 r,by positivity,fun g hg hb _ hv =>
    fix_rank (hb.trans (min_le_left _ _))
      (hh g hg (hb.trans (min_le_right _ _)) _ (silence_rank hv))⟩

end SimilarityDimension
