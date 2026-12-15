import SimilarityDimension.Delete
import SimilarityDimension.Angle

/-! Projected readings are submodular up to an angle-dependent constant. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

lemma budget {Ω K X Y Z T : Type*} [Fintype Ω] (μ : Law Ω) (k : Ω → K)
    (a : Ω → X) (b : Ω → Y) (c : Ω → Z) (d : Ω → T) :
    CE μ k c + CE μ k d ≤ CE μ k a + CE μ k b +
    (CE μ a d + CE μ b d + CE μ (finer a b) c) := by
  have h₁ := CE_upper μ c k (finer a b) le_rfl
  have h₂ := CE_coarse μ (finer k a) a d (fun _ _ h => (Prod.mk.inj h).2)
  have h₃ := CE_coarse μ (finer k b) b d (fun _ _ h => (Prod.mk.inj h).2)
  have h₄ := CE_exchange μ (finer k a) b d
  have h₅ := CE_coarse μ (finer (finer k a) d) (finer k d) b
    (fun _ _ h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj h).2)
  rw [CE_chain] at h₁
  linarith [CE_exchange μ k b d,CE_nn μ (finer (finer k a) b) d]

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

variable (V : Submodule ℝ E)

lemma projected_fee {V W : Submodule ℝ E} (h : V ≤ W) (n : ℕ) :
    CE (D.law n) (D.projectQ V) (D.projectQ W) ≤ cellFee E (finrank ℝ E) := by
  refine reading_fee _ _ (fun w => shadow W (D.P w)) fun x y he => ?_
  rw [← map_sub]
  refine (shadow_mono h _).trans ?_
  rw [map_sub]
  exact bucket_bound he

lemma proj_submod (W : Submodule ℝ E) : ∃ k : ℝ, ∀ n : ℕ,
    D.proj (V ⊓ W) n + D.proj (V ⊔ W) n ≤ D.proj V n + D.proj W n + k := by
  obtain ⟨R,hR⟩ := angle_bound V W
  let t := cellFee E (finrank ℝ E)
  refine ⟨t+t+cellFee E R,fun n => ?_⟩
  refine (budget (D.law n) D.L (D.projectQ V) (D.projectQ W)
    (D.projectQ (V ⊓ W)) (D.projectQ (V ⊔ W))).trans (add_le_add le_rfl
      (add_le_add (add_le_add (D.projected_fee le_sup_left _) (D.projected_fee le_sup_right _)) ?_))
  refine reading_fee _ _ (fun w => shadow (V ⊓ W) (D.P w)) fun x y e => ?_
  rw [←map_sub]
  apply hR <;> rw [map_sub]
  · exact bucket_bound (Prod.mk.inj e).1
  · exact bucket_bound (Prod.mk.inj e).2

end SIFS

end SimilarityDimension
