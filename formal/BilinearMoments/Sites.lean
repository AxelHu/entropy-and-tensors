import BilinearMoments.Coordinates
import BilinearMoments.Pairs
import BilinearMoments.Rows

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


open ExteriorSieve

variable [Fintype ι] (U : Option ι → Submodule K (Dual K V))

def lineSum : (V →ₗ[K] (ι → K)) →ₗ[K] Dual K V := ∑ i : ι, coord i

/-- With one component eliminated, the space of ordinary relations. -/
def ordinary : Submodule K (V →ₗ[K] (ι → K)) where
  carrier := {u | lineSum u ∈ U none ∧ ∀ i, coord i u ∈ U (some i)}
  add_mem' h g := by
    simp only [Set.mem_setOf_eq,map_add]
    exact ⟨add_mem h.1 g.1,fun i => add_mem (h.2 i) (g.2 i)⟩
  zero_mem' := by simp
  smul_mem' a _ h := by
    simp only [Set.mem_setOf_eq,map_smul]
    exact ⟨Submodule.smul_mem _ a h.1,fun i => Submodule.smul_mem _ a (h.2 i)⟩

lemma coord_image (i : ι) : (ordinary U).map (coord i) ≤ U (some i) := by
  rintro _ ⟨u,hu,rfl⟩
  exact hu.2 i

/-- The analogous space of bivector relations, in dual coordinates. -/
def exterior : Submodule K (Stack K V (Option ι)) where
  carrier := {F | (∀ v w, ∑ i, bil (F i) v w = 0) ∧ ∀ i v, bil (F i) v ∈ U i}
  add_mem' := by
    intro F G hF hG
    have he (i : Option ι) (v : V) :
        bil ((F+G) i) v = bil (F i) v + bil (G i) v := rfl
    refine ⟨?_,fun i v => by rw [he]; exact add_mem (hF.2 i v) (hG.2 i v)⟩
    intro v w
    simp only [he,LinearMap.add_apply,sum_add_distrib,hF.1,hG.1,add_zero]
  zero_mem' := by
    constructor
    · exact fun v w => sum_eq_zero (fun _ _ => rfl)
    exact fun i v => (U i).zero_mem
  smul_mem' := by
    intro a F hF
    have he (i : Option ι) (v : V) : bil ((a • F) i) v = a • bil (F i) v := rfl
    refine ⟨?_,fun i v => by rw [he]; exact Submodule.smul_mem _ a (hF.2 i v)⟩
    intro v w
    simp only [he,LinearMap.smul_apply,←smul_sum,hF.1,smul_zero]


end BilinearMoments
end
