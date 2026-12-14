import CountableCorner.Blocks

/-! Refinement and gluing along disjoint idempotents. -/
namespace CountableCorner
open LayerCriterion Submodule Finset Cardinal
noncomputable section
universe u
variable {R A : Type u} [CommRing R] [AddCommGroup A] [Module R A] {e d : R}

namespace Blocks
variable (b : Blocks e A) (c : Blocks d A)

def combine (he : e * e = e) : Blocks (e+(1-e)*d) A := by
  letI := b.small
  letI := c.small
  let v := Sum.elim b.v (fun j => (1-e) • c.v j)
  let q := Sum.elim (fun i => e • b.proj i) (fun j => (1-e) • c.proj j)
  refine ⟨b.I ⊕ c.I,inferInstance,v,?_,?_,q,?_,?_⟩
  · intro x
    rw [add_smul,mul_smul]
    apply Submodule.add_mem
    · have w : Set.range b.v ⊆ Set.range v := Set.range_subset_iff.mpr (fun i => ⟨Sum.inl i,rfl⟩)
      exact span_mono w (b.cover x)
    generalize h : d • x = y
    have g := h ▸ c.cover x
    clear h
    induction g using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j,rfl⟩ := hz
      exact subset_span ⟨Sum.inr j,rfl⟩
    | zero => simp
    | add _ _ _ _ f g => rw [smul_add]; exact Submodule.add_mem _ f g
    | smul r z _ f => rw [smul_comm]; exact Submodule.smul_mem _ _ f
  · intro i
    cases i with
    | inl i =>
      change _ • b.v i = b.v i
      rw [add_smul,mul_comm (1-e) d,mul_smul,sub_smul,one_smul,b.acts,sub_self,smul_zero,
        add_zero]
    | inr i =>
      change _ • (1-e) • c.v i = (1-e) • c.v i
      rw [←mul_smul,show (e+(1-e)*d)*(1-e)=(1-e)*d by
        linear_combination (d-1)*he,mul_smul,c.acts]
  · rintro (i|j)
    · change e • b.proj i (b.v i) = b.v i
      rw [b.fixes,b.acts]
    change (1-e) • c.proj j ((1-e) • c.v j) = (1-e) • c.v j
    rw [map_smul,c.fixes,←mul_smul,show (1-e)*(1-e)=1-e by linear_combination he]
  rintro (i|j) (k|l) n
  · change e • b.proj i (b.v k) = 0
    rw [b.kills _ _ (fun z => n (congrArg Sum.inl z)),smul_zero]
  · change e • b.proj i ((1-e) • c.v l) = 0
    rw [map_smul,←mul_smul,mul_sub,mul_one,he,sub_self,zero_smul]
  · change (1-e) • c.proj j (b.v k) = 0
    rw [←map_smul,sub_smul,one_smul,b.acts,sub_self,map_zero]
  change (1-e) • c.proj j ((1-e) • c.v l) = 0
  rw [map_smul,c.kills _ _ (fun z => n (congrArg Sum.inr z)),smul_zero,smul_zero]

end Blocks
end
end CountableCorner
