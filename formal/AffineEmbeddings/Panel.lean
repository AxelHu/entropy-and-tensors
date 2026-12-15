import AffineEmbeddings.Direction
import AffineEmbeddings.Conjugate

/-! Uniform control from the whole attractor, without assuming ambient affine spanning. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma lin_zero_of_differences (X : Set E) (L : (dir X) →L[ℝ] F)
    (h : ∀ x, ∀ hx : x ∈ X, ∀ y, ∀ hy : y ∈ X, L ⟨x-y, sub_mem_dir hx hy⟩ = 0) :
    L = 0 := by
  ext ⟨v,hv⟩
  change L ⟨v,hv⟩ = 0
  induction hv using Submodule.span_induction with
  | mem v hm =>
    obtain ⟨x,hx,y,hy,rfl⟩ := hm
    exact h x hx y hy
  | zero => exact L.map_zero
  | add x y hx hy h₁ h₂ =>
    change L (⟨x,hx⟩ + ⟨y,hy⟩) = 0
    rw [map_add,h₁,h₂,add_zero]
  | smul c x hx ih =>
    change L (c • (⟨x,hx⟩ : dir X)) = 0
    rw [map_smul,ih,smul_zero]

/-- A unit operator is detected by at least one difference in the source. -/
lemma panel_unit (J : Set E)
    (hz : ∀ L : E →L[ℝ] F, (∀ x ∈ J, L x = 0) → L = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L : E →L[ℝ] F, ‖L‖ = 1 →
    ∃ x ∈ J, δ < ‖L x‖ := by
  by_contra! h
  let K : ℕ → Set (E →L[ℝ] F) := fun n => {L | ‖L‖ = 1 ∧
    ∀ x ∈ J, ‖L x‖ ≤ 1/(n+1:ℝ)}
  have closed : ∀ n, IsClosed (K n) := by
    intro n
    unfold K
    simp only [Set.setOf_and, Set.setOf_forall]
    exact (isClosed_eq continuous_norm continuous_const).inter
      (isClosed_iInter (fun x => isClosed_iInter (fun _ =>
        isClosed_le (by fun_prop) continuous_const)))
  have cp : IsCompact (K 0) := by
    refine (isCompact_sphere (0:E →L[ℝ] F) 1).of_isClosed_subset (closed _) ?_
    exact fun L hL => Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact hL.1)
  have dec : ∀ n, K (n+1) ⊆ K n := by
    intro n L hL
    refine ⟨hL.1,fun x hx => (hL.2 x hx).trans ?_⟩
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  have ne : ∀ n, (K n).Nonempty := fun n => by
    obtain ⟨L,hL,b⟩ := h (1/(n+1:ℝ)) (by positivity)
    exact ⟨L,hL,b⟩
  obtain ⟨L,hL⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      K dec ne cp closed
  have hh := Set.mem_iInter.mp hL
  have hzero : L = 0 := by
    apply hz
    intro x hx
    by_contra hn
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hn)
    exact hn.not_ge ((hh n).2 x hx)
  have hone := (hh 0).1
  rw [hzero,norm_zero] at hone
  exact zero_ne_one hone

lemma panel_bound (J : Set E)
    (hz : ∀ L : E →L[ℝ] F, (∀ x ∈ J, L x = 0) → L = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : E →L[ℝ] F, ∀ R : ℝ, 0 ≤ R →
    (∀ x ∈ J, ‖L x‖ ≤ R) → ∀ x, ‖L x‖ ≤ C * R * ‖x‖ := by
  obtain ⟨δ,hδ,h⟩ := panel_unit J hz
  refine ⟨δ⁻¹, inv_pos.mpr hδ, ?_⟩
  intro L R hR hL x
  apply (L.le_opNorm x).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  by_cases h0 : L = 0
  · rw [h0,norm_zero]; positivity
  have hp := norm_pos_iff.mpr h0
  obtain ⟨y,hy,hly⟩ := h (‖L‖⁻¹ • L) ((norm_smul_of_nonneg (inv_pos.mpr hp).le L).trans
    (inv_mul_cancel₀ hp.ne'))
  rw [ContinuousLinearMap.smul_apply, norm_smul_of_nonneg (inv_pos.mpr hp).le] at hly
  rw [le_inv_mul_iff₀ hδ,mul_comm]
  exact (lt_inv_mul_iff₀ hp).mp hly |>.le.trans (hL y hy)

lemma panel (X : Set E) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : Emb E F, ∀ R : ℝ, 0 ≤ R →
    (∀ x ∈ X, dist (ev f x) (ev g x) ≤ R) →
    ∀ u ∈ dir X, ‖(f.1 - g.1) u‖ ≤ C * R * ‖u‖ := by
  let J : Set (dir X) := {v | ∃ x ∈ X, ∃ y ∈ X, x - y = v.1}
  have hz : ∀ L : (dir X) →L[ℝ] F, (∀ x ∈ J, L x = 0) → L = 0 := by
    intro L h
    exact lin_zero_of_differences X L (fun x hx y hy => h _ ⟨x,hx,y,hy,rfl⟩)
  obtain ⟨C,hC,h⟩ := panel_bound J hz
  refine ⟨2*C,by positivity,?_⟩
  intro f g R hR hs u hu
  let L := (f.1-g.1).comp (dir X).subtypeL
  have hm : ∀ v ∈ J, ‖L v‖ ≤ 2*R := by
    rintro ⟨v,hv⟩ ⟨x,hx,y,hy,he⟩
    change x - y = v at he
    change ‖f.1 v - g.1 v‖ ≤ 2*R
    rw [← he,← ev_sub,← ev_sub,sub_sub_sub_comm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      (by rw [← dist_eq_norm]; exact hs x hx)
      (by rw [← dist_eq_norm]; exact hs y hy))
  rw [mul_assoc 2 C R,mul_left_comm 2 C R]
  exact h L _ (by positivity) hm ⟨u,hu⟩

end AffineEmbeddings
