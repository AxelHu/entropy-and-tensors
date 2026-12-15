import SimilarityDimension.Derived
import SimilarityDimension.UnitCharacter

/-! No nonzero tangent of a closed derived group can commute with its parent group. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module Filter Topology Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {K : Subgroup (Spin E)} {X Y : Op E} {t : ℝ}

variable (V : Submodule ℂ (ComplexFrame E))

lemma charDet_derived (hc : IsClosed (K : Set (Spin E)))
    (hp : ∀ g ∈ K, ∀ v ∈ V, extend (mat g) v ∈ V) :
    ∀ g ∈ derived K, charDet V g = 1 := by
  have hm : ∀ a, ∀ b ∈ K, charDet V (a*b) = charDet V a * charDet V b :=
    fun a b hb => charDet_mul V a b (hp b hb)
  have hr (a : Spin E) (ha : a ∈ K) : charDet V a⁻¹ * charDet V a = 1 := by
    rw [←hm _ _ ha,inv_mul_cancel,charDet_one]
  let J : Subgroup (Spin E) := {
    carrier := {g | g ∈ K ∧ charDet V g = 1}
    one_mem' := ⟨K.one_mem,charDet_one V⟩
    mul_mem' := fun {a b} ha hb => ⟨K.mul_mem ha.1 hb.1,
      by rw [hm _ _ hb.1,ha.2,hb.2,one_mul]⟩
    inv_mem' := fun {a} ha => ⟨K.inv_mem ha.1,by simpa only [ha.2,mul_one] using hr a ha.1⟩ }
  have hj : IsClosed (J : Set (Spin E)) :=
    hc.inter (isClosed_eq (charDet_cont V) continuous_const)
  have hl : derived K ≤ J := by
    refine Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.mpr ?_) hj
    intro u hu w hw
    rw [commutatorElement_def]
    refine ⟨derived_le hc (derived_pair hu hw),?_⟩
    rw [hm _ _ (K.inv_mem hw),hm _ _ (K.inv_mem hu),hm _ _ hw]
    calc
      _ = (charDet V u⁻¹ * charDet V u) * (charDet V w⁻¹ * charDet V w) := by ring
      _ = 1 := by rw [hr _ hu,hr _ hw,one_mul]
  exact fun _ hg => (hl hg).2

theorem derived_central_zero (hc : IsClosed (K : Set (Spin E)))
    (hx : Jet (derived K) X) (hf : ∀ g ∈ K, twirl g X = X) : X = 0 := by
  by_contra h
  obtain ⟨c,v,hc',hv,he⟩ := hx.eigen h
  let W := (extend X).eigenspace c
  have hv' : v ∈ W := Module.End.mem_eigenspace_iff.mpr he
  letI : Nontrivial W := ⟨⟨⟨v,hv'⟩,0,fun he => hv (congrArg Subtype.val he)⟩⟩
  apply hc'
  refine hx.traceless W (charDet_derived W hc ?_) (fun _ hy =>
    Module.End.mem_eigenspace_iff.mp hy)
  intro g hg y hy
  have ho := congrArg extend ((twirl_fixed g X).mp (hf g hg))
  rw [map_mul,map_mul] at ho
  apply Module.End.mem_eigenspace_iff.mpr
  have hy' : extend X y = c • y := Module.End.mem_eigenspace_iff.mp hy
  rw [←Module.End.mul_apply,←ho,Module.End.mul_apply,hy',map_smul]

end SimilarityDimension
