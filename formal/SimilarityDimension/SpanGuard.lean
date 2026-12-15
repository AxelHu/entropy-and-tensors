import SimilarityDimension.OrbitFrame

/-! A guard selected before its tail, contracted to a uniform error. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

open Filter Topology

def Frame (b : ℕ) (δ : ℝ) :=
  ∀ p : Param E, ∃ w : W A b, ∀ z : E, ‖z‖ ≤ D.radius → δ*‖p‖ ≤ ‖evalAt (D.F w z) p‖

lemma fixed_unit_frame (h : D.Full) :
    ∃ (b : ℕ) (δ : ℝ), 0 < b ∧ 0 < δ ∧ ∀ p : Param E, ‖p‖ = 1 →
      ∃ w : W A b, ∀ z : E, ‖z‖ ≤ D.radius → δ ≤ ‖evalAt (D.F w z) p‖ := by
  obtain ⟨a⟩ := D.letters
  let x := ContractingWith.fixedPoint _ (D.letter_contracts a)
  obtain ⟨b,δ,hδ,hb⟩ := D.orbit_frame h x
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (D.rpos a).le (D.rlt a)).mul_const
    ((D.radius:ℝ)+‖x‖)
  rw [zero_mul] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually_lt_const
    (show 0 < δ/2 by positivity))
  refine ⟨b+N+1,δ/2,by omega,by positivity,fun p hp => ?_⟩
  obtain ⟨n,hn,v,hv⟩ := hb p hp
  let r := b+N+1-n
  have hr : N ≤ r := by unfold r;omega
  rw [show b+N+1 = n+r by unfold r;omega]
  let u : W A r := fun _ => a
  refine ⟨cat (v,u),fun z hz => ?_⟩
  have he := D.repeat_at a x (ContractingWith.fixedPoint_isFixedPt (D.letter_contracts a)) r
  have hx : ‖D.F u z-x‖ ≤ D.r a ^ r * ((D.radius:ℝ)+‖x‖) := by
    nth_rw 1 [←he.1]
    rw [D.F_dist,he.2]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hz le_rfl))
      (pow_nonneg (D.rpos _).le _)
  have hu : ‖evalAt (D.F (cat (v,u)) z) p - evalAt (D.F v x) p‖ ≤ δ/2 := by
    rw [F_cat,evalAt,evalAt,add_sub_add_left_eq_sub,←map_sub]
    refine (p.2.le_opNorm _).trans ?_
    rw [D.F_dist]
    refine (mul_le_of_le_one_left (mul_nonneg (D.Lpos _).le (norm_nonneg _)) ((norm_snd_le p).trans_eq hp)).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (D.Lone _)).trans (hx.trans (hN _ hr).le)
  linarith [abs_le.mp (abs_norm_sub_norm_le (evalAt (D.F (cat (v,u)) z) p)
    (evalAt (D.F v x) p)) |>.1]

lemma full_frame (h : D.Full) :
    ∃ (b : ℕ) (δ : ℝ), 0 < b ∧ 0 < δ ∧ D.Frame b δ := by
  obtain ⟨b,δ,hb,hd,hp⟩ := D.fixed_unit_frame h
  refine ⟨b,δ,hb,hd,fun p => ?_⟩
  by_cases h0 : p = 0
  · obtain ⟨a⟩ := D.letters
    exact ⟨fun _ => a,fun z _ => by simp [h0,evalAt]⟩
  have hn : 0 < ‖p‖ := norm_pos_iff.mpr h0
  obtain ⟨w,hw⟩ := hp (‖p‖⁻¹ • p) (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos
    (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne'])
  refine ⟨w,fun z hz => ?_⟩
  have he := hw z hz
  simp only [evalAt,Prod.smul_fst,Prod.smul_snd,ContinuousLinearMap.smul_apply,
    ←smul_add,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
    le_inv_mul_iff₀ hn] at he
  rwa [mul_comm]

lemma probe_of_full (h : D.Full) : ∃ b δ, 0 < δ ∧ D.Spans b δ := by
  obtain ⟨b,δ,_,hd,hf⟩ := D.full_frame h
  refine ⟨b,δ,hd,fun p z hz => ?_⟩
  obtain ⟨w,hw⟩ := hf p
  exact ⟨w,hw _ hz⟩


end SIFS

end SimilarityDimension
