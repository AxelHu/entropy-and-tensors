import FixedSlices.Tariff

/-! A strict local upward minimum already pays the exact-map entropy. -/
noncomputable section
namespace SimilarityDimension.SIFS
open Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (D : SIFS A E)

variable (V : Submodule ℝ E) (h : D.Stable V) (W : Submodule ℝ Vᗮ)

lemma stable_pre (hw : (D.down V h).Stable W) : D.Stable (pre V W) := by
  apply (D.stable_iff _).mpr
  intro a x hx
  rw [pre_mem] at hx ⊢
  rw [←rotate_out V (D.U a) (D.one_turn V h a)]
  exact ((D.down V h).stable_iff W).mp hw a _ hx

lemma costV_pre (hw : (D.down V h).Stable W) (hs : (D.down V h).Saturated W) :
    D.costV (pre V W) ≤ D.costV V := by
  let Q := D.down V h
  have hl := D.stable_pre V h W hw
  have he := (Q.proj_limit W hw).add
    (tendsto_const_div_atTop_nhds_zero_nat (cellFee E (finrank ℝ Vᗮ)))
  rw [add_zero] at he
  have hp : (D.down (pre V W) hl).s ≤ (Q.down W hw).s := by
    refine le_of_tendsto_of_tendsto (D.proj_limit _ hl) he ?_
    filter_upwards with n
    rw [←add_div]
    exact div_le_div_of_nonneg_right (D.down_twice V h W n) (Nat.cast_nonneg _)
  have hr : (finrank ℝ (pre V W) : ℝ) ≤ finrank ℝ V + (finrank ℝ W:ℝ) := by
    exact_mod_cast pre_rank V W
  have hx := Q.down_tight W hw hs
  change Q.s = _ + _ * D.chi at hx
  rw [D.costV_eq _ hl,D.costV_eq V h]
  apply le_of_mul_le_mul_right _ D.chi_pos
  rw [add_mul,add_mul,div_mul_cancel₀ _ D.chi_pos.ne',div_mul_cancel₀ _ D.chi_pos.ne']
  linarith only [mul_le_mul_of_nonneg_right hr D.chi_pos.le,hp,hx]

lemma strict_costV (hi : ∀ U, D.Stable U → V < U → D.costV V < D.costV U) :
    (D.down V h).Strict := by
  intro W hw hs
  apply pre_bot V W
  have h₀ : V ≤ pre V W := by
    intro x hx
    rw [pre_mem,(out_zero V x).mpr hx]
    exact W.zero_mem
  by_contra he
  have e : V < pre V W := lt_iff_le_not_ge.mpr ⟨h₀,he⟩
  exact (hi _ (D.stable_pre V h W hw) e).not_ge (D.costV_pre V h W hw hs)

lemma costV_exact (hf : D.Full)
    (hi : ∀ U, D.Stable U → V < U → D.costV V < D.costV U) :
    D.costV V = finrank ℝ V + (D.down V h).rate / D.chi := by
  rw [D.costV_eq _ h,(D.down V h).strict_general
    (D.strict_costV V h hi) (D.down_full V h hf)]

lemma costV_live (hf : D.Full) (hr : D.dim < D.rate / D.chi) :
    ∃ U, D.Stable U ∧ 1 ≤ finrank ℝ U ∧ D.costV U ≤ D.dim := by
  obtain ⟨U,hs,hm,hu⟩ := D.largest
  have hne : U ≠ ⊥ := by
    intro e
    have hl : D.Strict := fun W _ hW => bot_unique ((hm W hW).trans_eq e)
    rw [dim,D.strict_general hl hf] at hr
    exact lt_irrefl _ hr
  have hd := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hne)
  rw [finrank_bot] at hd
  refine ⟨U,hu,hd,?_⟩
  rw [D.costV_eq U hu,dim,le_div_iff₀ D.chi_pos,add_mul,div_mul_cancel₀ _ D.chi_pos.ne',
    add_comm,D.down_tight U hu hs]

end SimilarityDimension.SIFS
