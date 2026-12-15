import SimilarityDimension.Secants
import Mathlib.GroupTheory.Commutator.Basic

/-! Closed derived groups and their relative normality. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module Filter Topology Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def derived (K : Subgroup (Spin E)) := (⁅K,K⁆ : Subgroup (Spin E)).topologicalClosure

def InvariantUnder (K H : Subgroup (Spin E)) :=
  ∀ g ∈ K, ∀ u ∈ H, g*u*g⁻¹ ∈ H

variable {K H : Subgroup (Spin E)}

lemma derived_closed (K : Subgroup (Spin E)) : IsClosed (derived K : Set (Spin E)) :=
  Subgroup.isClosed_topologicalClosure _

lemma derived_le (hc : IsClosed (K : Set (Spin E))) : derived K ≤ K := by
  refine Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.mpr ?_) hc
  intro g hg u hu
  rw [commutatorElement_def]
  exact K.mul_mem (K.mul_mem (K.mul_mem hg hu) (K.inv_mem hg)) (K.inv_mem hu)

lemma derived_pair {g u : Spin E} (hg : g ∈ K) (hu : u ∈ K) :
    g*u*g⁻¹*u⁻¹ ∈ derived K := by
  rw [←commutatorElement_def]
  exact Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator hg hu)

lemma InvariantUnder.derived (h : InvariantUnder K H) :
    InvariantUnder K (SimilarityDimension.derived H) := by
  intro g hg u hu
  let Q := SimilarityDimension.derived H
  have hf : IsClosed {x : Spin E | g*x*g⁻¹ ∈ Q} :=
    (derived_closed H).preimage (by fun_prop : Continuous (fun x => g*x*g⁻¹))
  refine closure_minimal ?_ hf (show u ∈ closure ((⁅H,H⁆ : Subgroup (Spin E)) : Set _) from hu)
  intro x hx
  change x ∈ (⁅H,H⁆ : Subgroup (Spin E)) at hx
  rw [Subgroup.commutator_def] at hx
  change g*x*g⁻¹ ∈ Q
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨v,hv,w,hw,rfl⟩ := hx
    have ht := derived_pair (h g hg v hv) (h g hg w hw)
    rw [commutatorElement_def]
    convert ht using 1
    group
  | one => simp
  | mul x y _ _ ix iy =>
    convert Q.mul_mem ix iy using 1
    group
  | inv x _ ih =>
    simpa only [mul_inv_rev,inv_inv,mul_assoc] using Q.inv_mem ih

lemma InvariantUnder.jet (h : InvariantUnder K H) {g : Spin E} (hg : g ∈ K)
    {X : Op E} (hx : Jet H X) : Jet H (twirl g X) := by
  intro ε he
  obtain ⟨u,t,hu,ht,hl,ha⟩ := hx ε he
  refine ⟨g*u*g⁻¹,t,h g hg u hu,ht,hl,?_⟩
  rw [←twirl_depart,←map_smul,←map_sub,LinearIsometry.norm_map]
  exact ha

end SimilarityDimension
