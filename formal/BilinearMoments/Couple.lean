import BilinearMoments.Offset

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


open ExteriorSieve FactorialThreshold

namespace Chart
variable [Fintype ι] {D : Chart K V X ι} {F : Stack K V (Option ι)}


variable (D : Chart K V X ι)
  {Y Z : Type} [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
variable (k : ι) (J : Y →ₗ[K] V) (H : Z →ₗ[K] V)

def couple : Stack K X ι →ₗ[K] (Y → Z → K) where
  toFun A y z := ∑ i, A i ![D.edge (some i) (some k) J y,D.edge (some i) none H z]
  map_add' _ _ := by ext; simp [sum_add_distrib]
  map_smul' _ _ := by ext; simp [mul_sum]

lemma single_visible (i : ι) :
    Visible i (D.couple k J H) (D.edge (some i) (some k) J) (D.edge (some i) none H) := by
  intro B y z
  change (∑ j, (Pi.single i B : Stack K X ι) j
    ![D.edge (some j) (some k) J y,D.edge (some j) none H z]) = _
  rw [sum_eq_single i,Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    rfl
  simp

lemma on_cross
    (hJ : ∀ i, ∀ y, J y ∈ D.P (some i))
    (hH : ∀ i, i ≠ some k → ∀ z, H z ∈ D.P i) :
    D.rel.map D.tops ≤ LinearMap.ker (D.couple k J H) := by
  rintro _ ⟨F,hf,rfl⟩
  rw [LinearMap.mem_ker]
  funext y z
  have hs := hf.1 (D.offset (some k) (J y)) (D.offset none (H z))
  rw [Fintype.sum_option,swipe hf none (hH none (by simp) z),zero_add] at hs
  refine Eq.trans ?_ hs
  apply sum_congr rfl
  intro i _
  by_cases hi : i = k
  · subst i
    rw [wipe hf _ (hJ _ _)]
    change (pull D.L 2 (F (some k))) ![D.edge (some k) (some k) J y,
      D.edge (some k) none H z] = 0
    have he : D.edge (some k) (some k) J y = 0 := by simp [edge]
    rw [he,zero_left]
  rw [replace_both hf _ (D.offset_mem _ _ (hJ i y))
      (D.offset_mem _ _ (hH _ (by simpa using hi) z)),D.off_edge,D.off_edge]
  rfl

end Chart

end BilinearMoments
end
