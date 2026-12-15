import SimilarityDimension.QuotientEntropy

/-! Normalized projected grid rates, with the dimension of the deleted space added back. -/
noncomputable section
namespace SimilarityDimension.SIFS
open Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (D : SIFS A E)

variable (V W : Submodule ℝ E)

def costV := if h : D.Stable V then (finrank ℝ V : ℝ) + (D.down V h).s / D.chi else 0

lemma costV_eq (h : D.Stable V) :
    D.costV V = (finrank ℝ V : ℝ) + (D.down V h).s / D.chi := dif_pos h

lemma costV_bot : D.costV ⊥ = D.dim := by
  have e := D.down_tight ⊥ D.stable_bot D.bot_saturated
  simp only [finrank_bot,Nat.cast_zero,zero_mul,add_zero] at e
  rw [D.costV_eq ⊥ D.stable_bot,dim,e,finrank_bot,Nat.cast_zero,zero_add]

lemma costV_le (h : D.Stable V) : D.dim ≤ D.costV V := by
  rw [D.costV_eq V h,dim,div_le_iff₀ D.chi_pos,add_mul,div_mul_cancel₀ _ D.chi_pos.ne',add_comm]
  exact D.down_tariff V h

lemma proj_limit (h : D.Stable V) :
    Tendsto (fun n : ℕ => D.proj V n / n) atTop (𝓝 ((D.down V h).s)) := by
  let Q := D.down V h
  have h₁ := Q.reading_limit.sub (tendsto_const_div_atTop_nhds_zero_nat
    (cellFee Vᗮ (finrank ℝ E)))
  have h₂ := Q.reading_limit.add (tendsto_const_div_atTop_nhds_zero_nat
    (cellFee E (finrank ℝ Vᗮ)))
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂
  · intro n
    simp only [←sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (D.down_upper V h n))
      (Nat.cast_nonneg _)
  · intro n
    simp only [←add_div]
    exact div_le_div_of_nonneg_right (D.down_lower V h n) (Nat.cast_nonneg _)

lemma costV_limit (h : D.Stable V) :
    Tendsto (fun n : ℕ => (finrank ℝ V : ℝ) * D.chi + D.proj V n / n)
      atTop (𝓝 (D.costV V * D.chi)) := by
  rw [D.costV_eq V h,add_mul,div_mul_cancel₀ _ D.chi_pos.ne']
  exact (D.proj_limit V h).const_add _

lemma stable_sup (hv : D.Stable V) (hw : D.Stable W) : D.Stable (V ⊔ W) := by
  apply (D.stable_iff _).mpr
  intro a x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,(D.stable_iff V).mp hv a _ hy,_,
    (D.stable_iff W).mp hw a _ hz,rfl⟩

lemma stable_inf (hv : D.Stable V) (hw : D.Stable W) : D.Stable (V ⊓ W) := by
  apply (D.stable_iff _).mpr
  intro a x hx
  exact ⟨(D.stable_iff V).mp hv a x hx.1,(D.stable_iff W).mp hw a x hx.2⟩

lemma costV_submod (hv : D.Stable V) (hw : D.Stable W) :
    D.costV (V ⊔ W) + D.dim ≤ D.costV V + D.costV W := by
  have hi := D.stable_inf V W hv hw
  have hs := D.stable_sup V W hv hw
  obtain ⟨c,hc⟩ := D.proj_submod V W
  have h₁ := (D.costV_limit (V ⊔ W) hs).add (D.costV_limit (V ⊓ W) hi)
  have h₂ := ((D.costV_limit V hv).add (D.costV_limit W hw)).add
    (tendsto_const_div_atTop_nhds_zero_nat c)
  rw [add_zero] at h₂
  refine (add_le_add le_rfl (D.costV_le _ hi)).trans ?_
  apply le_of_mul_le_mul_right _ D.chi_pos
  rw [add_mul,add_mul]
  refine le_of_tendsto_of_tendsto h₁ h₂ ?_
  filter_upwards with n
  have hr : (finrank ℝ ↥(V ⊔ W) : ℝ) + finrank ℝ ↥(V ⊓ W) =
      finrank ℝ V + finrank ℝ W := by exact_mod_cast V.finrank_sup_add_finrank_inf_eq W
  have he := div_le_div_of_nonneg_right (hc n) (Nat.cast_nonneg (α:=ℝ) n)
  rw [add_div,add_div,add_div] at he
  linarith only [he,congrArg (fun x => x * D.chi) hr]

end SimilarityDimension.SIFS
