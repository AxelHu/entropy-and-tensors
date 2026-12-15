import SimilarityDimension.Jets

/-! Linearity of the tangent cone and its uniform quadratic paths. -/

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
lemma jet_of_curve {C : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ g ∈ K, ‖depart g - t • X‖ ≤ C*t^2) :
    Jet K X := by
  intro ε he
  let t := min 1 (ε/(|C|+1))
  have ht : 0 < t := by unfold t; positivity
  have hu : t * (|C|+1) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨g,hg,hb⟩ := h t ht.le (min_le_left _ _)
  refine ⟨g,t,hg,ht,by linarith [mul_nonneg ht.le (abs_nonneg C)],hb.trans ?_⟩
  linarith [mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg t),
    mul_le_mul_of_nonneg_left hu ht.le,sq_nonneg t]

def rampCost (X : Op E) := ‖X‖^2 + ‖X‖

omit [FiniteDimensional ℝ E] in
lemma jet_size {g : Spin E} (hp : ‖depart g - t • X‖ ≤ (t*‖X‖)^2)
    (ht : 0 ≤ t) (hu : t ≤ 1) : ‖depart g‖ ≤ t * rampCost X := by
  refine (retract g t X ht).trans ?_
  unfold rampCost
  linarith only [hp,mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ht hu) (sq_nonneg ‖X‖)]

lemma Jet.add (hx : Jet K X) (hy : Jet K Y) (hc : IsClosed (K : Set (Spin E))) :
    Jet K (X+Y) := by
  apply jet_of_curve (C:=‖X‖^2+‖Y‖^2+rampCost X*rampCost Y)
  intro t ht hu
  obtain ⟨g,hg,he,_⟩ := hx.path hc ht
  obtain ⟨u,hk,hf,_⟩ := hy.path hc ht
  have hb := jet_size he ht hu
  have hh := jet_size hf ht hu
  refine ⟨g*u,K.mul_mem hg hk,?_⟩
  rw [smul_add]
  refine (first_mix _ _ _ _).trans ?_
  linarith only [he,hf,mul_le_mul hb hh (norm_nonneg _) ((norm_nonneg _).trans hb)]

omit [FiniteDimensional ℝ E] in
lemma inverse_error (g : Spin E) (X : Op E) :
    ‖depart g⁻¹ - -X‖ ≤ ‖depart g-X‖ + ‖depart g‖^2 := by
  have he : depart g⁻¹ - -X = -(depart g-X) - depart g⁻¹*depart g := by
    rw [←sub_eq_iff_eq_add'.mpr (depart_mix g⁻¹ g)]
    simp
    abel
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add (norm_neg _).le ((norm_mul_le _ _).trans_eq ?_))
  rw [depart_norm g⁻¹,←inv_one (G:=Spin E),spin_dist_inv,depart_norm,pow_two]

lemma Jet.neg (hx : Jet K X) (hc : IsClosed (K : Set (Spin E))) :
    Jet K (-X) := by
  apply jet_of_curve (C:=‖X‖^2+(rampCost X)^2)
  intro t ht hu
  obtain ⟨g,hg,he,_⟩ := hx.path hc ht
  refine ⟨g⁻¹,K.inv_mem hg,?_⟩
  rw [smul_neg]
  refine (inverse_error _ _).trans ?_
  linarith only [he,pow_le_pow_left₀ (norm_nonneg _) (jet_size he ht hu) 2]

lemma Jet.smul_pos (hx : Jet K X) (hc : IsClosed (K : Set (Spin E))) {a : ℝ} (ha : 0 ≤ a) :
    Jet K (a • X) := by
  apply jet_of_curve (C:=(a*‖X‖)^2)
  intro t ht _
  obtain ⟨g,hg,he,_⟩ := hx.path hc (mul_nonneg ht ha)
  exact ⟨g,hg,by rw [smul_smul]; exact he.trans_eq (by ring)⟩

def tangent (K : Subgroup (Spin E)) (hc : IsClosed (K : Set (Spin E))) :
    Submodule ℝ (Op E) where
  carrier := {X | Jet K X}
  zero_mem' := jet_of_curve (C:=0) fun t _ _ => ⟨1,K.one_mem,by simp⟩
  add_mem' hx hy := Jet.add hx hy hc
  smul_mem' a X hx := by
    rcases le_total 0 a with ha|ha
    · exact Jet.smul_pos hx hc ha
    simpa using (Jet.neg hx hc).smul_pos hc (neg_nonneg.mpr ha)

lemma tangent_mem (hc : IsClosed (K : Set (Spin E))) : X ∈ tangent K hc ↔ Jet K X := Iff.rfl

end SimilarityDimension
