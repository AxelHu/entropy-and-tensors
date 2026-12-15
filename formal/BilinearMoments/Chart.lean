import BilinearMoments.JointCost
import BilinearMoments.Pairs

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


open ExteriorSieve

/-- The dual graph chart. P_i consists of inputs with the i-th
private coordinate zero. The last axiom allows arbitrary private
coordinates to be prescribed one at a time. -/
structure Chart (K V X ι : Type) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup X] [Module K X] where
  L : X →ₗ[K] V
  g : Option ι → V →ₗ[K] X
  P : Option ι → Submodule K V
  retract : ∀ i x, g i (L x) = x
  common : ∀ i x, L x ∈ P i
  privatePart : ∀ i v, ∃ y, v-y ∈ P i ∧ ∀ j, j ≠ i → y ∈ P j

namespace Chart
variable [Fintype ι] (D : Chart K V X ι)

def rel : Submodule K (Stack K V (Option ι)) where
  carrier := {F | (∀ v w, ∑ i, bil (F i) v w = 0) ∧
    ∀ i v, v ∈ D.P i → ∀ w, bil (F i) v w = bil (F i) (D.L (D.g i v)) w}
  add_mem' := by
    intro F G hF hG
    have he (i : Option ι) (v w : V) :
        bil ((F+G) i) v w = bil (F i) v w + bil (G i) v w := rfl
    constructor
    · intro v w
      simp only [he,sum_add_distrib,hF.1,hG.1,add_zero]
    · intro i v hv w
      rw [he,he,hF.2 i v hv,hG.2 i v hv]
  zero_mem' := by
    constructor
    · exact fun v w => sum_eq_zero (fun _ _ => rfl)
    exact fun _ _ _ _ => rfl
  smul_mem' := by
    intro a F hF
    have he (i : Option ι) (v w : V) : bil ((a • F) i) v w = a • bil (F i) v w := rfl
    constructor
    · intro v w
      simp only [he,←smul_sum,hF.1,smul_zero]
    · intro i v hv w
      rw [he,he,hF.2 i v hv]

def tops : Stack K V (Option ι) →ₗ[K] Stack K X ι where
  toFun F i := pull D.L 2 (F (some i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {D} {F : Stack K V (Option ι)}

lemma replace_left (h : F ∈ D.rel) (i : Option ι) {v : V} (hv : v ∈ D.P i) (w : V) :
    bil (F i) v w = bil (F i) (D.L (D.g i v)) w := h.2 i v hv w

lemma replace_right (h : F ∈ D.rel) (i : Option ι) (v : V) {w : V} (hw : w ∈ D.P i) :
    bil (F i) v w = bil (F i) v (D.L (D.g i w)) := by
  rw [reflect _ v w,replace_left h i hw,reflect _ v (D.L _)]

lemma replace_both (h : F ∈ D.rel) (i : Option ι) {v w : V} (hv : v ∈ D.P i)
    (hw : w ∈ D.P i) :
    bil (F i) v w = bil (pull D.L 2 (F i)) (D.g i v) (D.g i w) := by
  rw [replace_left h i hv,replace_right h i _ hw,eval_pull]

end Chart

end BilinearMoments
end
