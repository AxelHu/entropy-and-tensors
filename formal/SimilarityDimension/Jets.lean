import SimilarityDimension.FirstOrder

/-! Integrating a limit of secants by integer powers. The rotations obtained commute with every matrix commuting with the tangent. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module Filter Topology Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {K : Subgroup (Spin E)} {X Y : Op E} {t : ℝ}

/-- The (right) tangent cone specified via arbitrarily small secants. -/
def Jet (K : Subgroup (Spin E)) (X : Op E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (g : Spin E) (t : ℝ), g ∈ K ∧ 0 < t ∧ t ≤ ε ∧
    ‖depart g - t • X‖ ≤ t*ε

omit [FiniteDimensional ℝ E] in
lemma Jet.scale (h : Jet K X) (ht : 0 ≤ t) {ε : ℝ} (he : 0 < ε) :
    ∃ g ∈ K, ‖depart g - t • X‖ ≤ t*ε+(t*(ε+‖X‖))^2+ε*‖X‖ ∧
    ∀ Y : Op E, X*Y = Y*X → ‖mat g*Y-Y*mat g‖ ≤ 2*t*ε*‖Y‖ := by
  obtain ⟨a,s,ha,hs,hl,hh⟩ := h ε he
  let k := ⌊t/s⌋₊
  have hu : (k:ℝ)*s ≤ t := (le_div_iff₀ hs).mp (Nat.floor_le (by positivity))
  have hd : t < (k+1)*s := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one _)
  have hk : 0 ≤ (k:ℝ) := by positivity
  have hb : ‖depart a‖ ≤ s*(ε+‖X‖) := by
    rw [mul_add]
    exact (retract a s X hs.le).trans (add_le_add hh le_rfl)
  have h1 : k * ‖depart a - s • X‖ ≤ t*ε := by
    simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hh hk).trans
      (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hu he.le : (k:ℝ)*(s*ε) ≤ t*ε)
  refine ⟨a^k,K.pow_mem ha k,?_,?_⟩
  · have h2 : k * ‖depart a‖ ≤ t*(ε+‖X‖) := by
      exact (mul_le_mul_of_nonneg_left hb hk).trans (by
        rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hu (by positivity))
    refine (norm_sub_le_norm_sub_add_norm_sub _ (k • s • X) _).trans
      (add_le_add ((powers_error a (s • X) k).trans (add_le_add h1
        (pow_le_pow_left₀ (by positivity) h2 2))) ?_)
    rw [←Nat.cast_smul_eq_nsmul ℝ,smul_smul,←sub_smul,norm_smul,
      Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hu)]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  intro Y hy
  have hsm : (s • X)*Y = Y*(s • X) := by rw [smul_mul_assoc,mul_smul_comm,hy]
  refine (commute_iter a Y k).trans ((mul_le_mul_of_nonneg_left (commute_error a _ _ hsm) hk).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right h1 (norm_nonneg Y)]

lemma Jet.path (h : Jet K X) (hc : IsClosed (K : Set (Spin E))) (ht : 0 ≤ t) :
    ∃ g ∈ K, ‖depart g - t • X‖ ≤ (t*‖X‖)^2 ∧
    ∀ Y : Op E, X*Y = Y*X → mat g*Y=Y*mat g := by
  let ε := fun n : ℕ => 1/((n:ℝ)+1)
  choose u hu he hm using fun n => h.scale ht (ε:=ε n) (by unfold ε;positivity)
  obtain ⟨g,hg,φ,hφ,hl⟩ := hc.isCompact.tendsto_subseq (x:=u) hu
  have hz : Tendsto (ε ∘ φ) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hf := mat_cont.continuousAt.tendsto.comp hl
  refine ⟨g,hg,?_,fun Y hy => ?_⟩
  · have ht' := tendsto_const_nhds (x:=t) (f:=(atTop : Filter ℕ))
    have ht'' := tendsto_const_nhds (x:=‖X‖) (f:=(atTop : Filter ℕ))
    have h1 := le_of_tendsto_of_tendsto'
      (((depart_cont.continuousAt.tendsto.comp hl).sub_const (t • X)).norm)
      (((ht'.mul hz).add ((ht'.mul (hz.add ht'')).pow 2)).add (hz.mul ht'')) (fun n => he (φ n))
    simpa using h1
  have h1 := le_of_tendsto_of_tendsto'
    (((hf.mul_const Y).sub (hf.const_mul Y)).norm)
    ((hz.const_mul (2*t)).mul_const ‖Y‖) (fun n => hm (φ n) Y hy)
  simpa [sub_eq_zero] using h1

end SimilarityDimension
