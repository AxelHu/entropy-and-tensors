import SimilarityDimension.Probes
import Mathlib.Topology.MetricSpace.Contracting

/-! No proper nonempty forward-invariant affine subspace: every semigroup orbit affinely spans. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

def Full : Prop := ∀ (x : E) (V : Submodule ℝ E),
  (∀ a y, y-x ∈ V → D.letter a y-x ∈ V) → V = ⊤

lemma letter_diff (a : A) (x y : E) :
    D.letter a y - D.letter a x = D.r a • D.U a (y-x) := by
  rw [letter,letter,add_sub_add_left_eq_sub,map_sub,smul_sub]

lemma letter_norm (a : A) (x y : E) :
    ‖D.letter a y-D.letter a x‖ = D.r a * ‖y-x‖ := by
  rw [D.letter_diff,norm_smul,Real.norm_eq_abs,abs_of_pos (D.rpos _),
    LinearIsometryEquiv.norm_map]

lemma letter_contracts (a : A) : ContractingWith ⟨D.r a,(D.rpos a).le⟩ (D.letter a) := by
  refine ⟨D.rlt _,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [dist_eq_norm,D.letter_norm,dist_eq_norm]
  exact le_rfl

lemma orbit (h : D.Full) (x : E) :
    Submodule.span ℝ (Set.range (fun w : List A => w.foldr D.letter x - x)) = ⊤ := by
  let V := Submodule.span ℝ (Set.range (fun w : List A => w.foldr D.letter x - x))
  have hw (w : List A) : w.foldr D.letter x - x ∈ V :=
    Submodule.subset_span (Set.mem_range_self w)
  apply h x
  intro a y hy
  have hc (z : E) (hz : z ∈ V) : D.r a • D.U a z ∈ V := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨w,rfl⟩ := hz
      rw [←D.letter_diff]
      have h1 : D.letter a (w.foldr D.letter x)-x ∈ V := hw (a::w)
      have h2 : D.letter a x-x ∈ V := hw [a]
      simpa only [sub_sub_sub_cancel_right] using V.sub_mem h1 h2
    | zero => simp
    | add u v _ _ hu hv => rw [map_add,smul_add];exact V.add_mem hu hv
    | smul r z _ hz => rw [map_smul,smul_comm];exact V.smul_mem r hz
  have he := hc (y-x) hy
  rw [←D.letter_diff] at he
  exact (sub_add_sub_cancel (D.letter a y) (D.letter a x) x) ▸
    V.add_mem he (show D.letter a x-x ∈ V from hw [a])

lemma moving_orbit (h : D.Full) (x : E) (p : Param E) (hp : p ≠ 0) :
    ∃ n : ℕ, ∃ w : W A n, 0 < ‖evalAt (D.F w x) p‖ := by
  by_contra! hh
  have hz (w : List A) : evalAt (w.foldr D.letter x) p = 0 := by
    have he := hh _ w.get
    simp only [F,B,L,O,List.ofFn_get,←D.act] at he
    exact norm_le_zero_iff.mp he
  have h0 : p.1 + p.2 x = 0 := hz []
  have h1 : (⊤ : Submodule ℝ E) ≤ LinearMap.ker p.2.toLinearMap := by
    rw [←D.orbit h x,Submodule.span_le]
    rintro _ ⟨w,rfl⟩
    change p.2 (_ - x) = 0
    rw [map_sub,sub_eq_zero]
    exact add_left_cancel ((hz w).trans h0.symm)
  have he (z : E) : p.2 z = 0 := h1 (show z ∈ (⊤ : Submodule ℝ E) from trivial)
  exact hp (Prod.ext (by simpa [he] using h0) (ContinuousLinearMap.ext he))


end SIFS

end SimilarityDimension
