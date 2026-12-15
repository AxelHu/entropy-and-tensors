import SimilarityDimension.QuotientSpace

/-! A kernel in the quotient lifts at most additively in dimension, with no metric loss. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

open Submodule
variable (V : Submodule ℝ E)

variable (W : Submodule ℝ Vᗮ)

def pre := W.comap (out V).toLinearMap

@[simp] lemma pre_mem {x : E} : x ∈ pre V W ↔ out V x ∈ W := Iff.rfl

lemma pre_rank : finrank ℝ (pre V W) ≤ finrank ℝ V + finrank ℝ W := by
  have h : pre V W ≤ V ⊔ W.map Vᗮ.subtype := by
    intro x hx
    exact Submodule.mem_sup.mpr ⟨_,V.starProjection_apply_mem x,_,
      ⟨out V x,hx,rfl⟩,split_shadow V x⟩
  refine (Submodule.finrank_mono h).trans ?_
  have hr := V.finrank_sup_add_finrank_inf_eq (W.map Vᗮ.subtype)
  have hl := Submodule.finrank_map_le Vᗮ.subtype W
  omega

lemma pre_top (h : pre V W = ⊤) : W = ⊤ := by
  rw [eq_top_iff]
  intro x _
  simpa using (show out V (x:E) ∈ W from (pre_mem V W).mp (by rw [h]; trivial))

lemma pre_bot (h : pre V W ≤ V) : W = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hh : out V (x:E) ∈ W := (out_val V x).symm ▸ hx
  simpa using (out_zero V (x:E)).mpr (h ((pre_mem V W).mpr hh))

lemma pre_norm (x : E) : ‖shadow (pre V W) x‖ ≤ ‖shadow W (out V x)‖ := by
  let y := shadow W (out V x)
  have he : shadow (pre V W) x = shadow (pre V W) (y:E) := by
    rw [shadow_eq,pre_mem,map_sub,out_val]
    rw [show y = _ from rfl,←zero_shadow, map_sub, shadow_smaller (V:=W) le_rfl, sub_self]
  rw [he]
  exact shadow_bound _ _

end SimilarityDimension
