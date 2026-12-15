import BilinearMoments.Annihilator
import BilinearMoments.Blocks

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


namespace Chart

variable (D : Chart K V X ι)

def annihilatorSite (i : Option ι) : Submodule K V :=
  D.P i ⊓ (D.g i).ker

variable [Fintype ι]

/-- Identify the graph-chart kernel with the intrinsic space of bivector relations. -/
theorem graph_rel :
    D.rel = exterior (fun i => (D.annihilatorSite i).dualAnnihilator) := by
  apply le_antisymm
  · intro F hF
    refine ⟨hF.1,?_⟩
    intro i v
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    have he : D.g i w = 0 := hw.2
    rw [replace_right hF i v hw.1,he,map_zero,reflect,map_zero,LinearMap.zero_apply,neg_zero]
  intro F hF
  refine ⟨hF.1,?_⟩
  intro i v hv w
  have hh := hF.2 i w
  rw [Submodule.mem_dualAnnihilator] at hh
  have h₀ := hh (D.offset i v)
    ⟨D.offset_mem i i hv, by
       change D.g i (D.offset i v) = 0
       rw [offset,map_sub,D.retract,sub_self]⟩
  rw [offset,map_sub,sub_eq_zero] at h₀
  rw [reflect _ v w,h₀,reflect _ _ w]

end Chart


end BilinearMoments
end
