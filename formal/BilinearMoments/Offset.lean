import BilinearMoments.Chart

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


open ExteriorSieve FactorialThreshold

namespace Chart
variable [Fintype ι] {D : Chart K V X ι} {F : Stack K V (Option ι)}


variable (D) {U : Type} [AddCommGroup U] [Module K U]

def offset (i : Option ι) (v : V) := v - D.L (D.g i v)

def edge (p q : Option ι) (R : U →ₗ[K] V) := ((D.g p)-(D.g q)).comp R

def commonRows (R : U →ₗ[K] V) : U →ₗ[K] (ι → X) :=
  LinearMap.pi fun i => D.edge (some i) none R

omit [Fintype ι] in
lemma offset_mem (i j : Option ι) {v : V} (h : v ∈ D.P i) :
    D.offset j v ∈ D.P i := (D.P i).sub_mem h (D.common i _)

omit [Fintype ι] in
lemma off_edge (i j : Option ι) (R : U →ₗ[K] V) (u : U) :
    D.g i (D.offset j (R u)) = D.edge i j R u := by
  rw [offset,map_sub,D.retract]
  rfl

variable {D}

lemma wipe (h : F ∈ D.rel) (i : Option ι) {v : V} (hv : v ∈ D.P i) (w : V) :
    bil (F i) (D.offset i v) w = 0 := by
  rw [offset,map_sub,LinearMap.sub_apply,replace_left h i hv,sub_self]

lemma swipe (h : F ∈ D.rel) (i : Option ι) {v : V} (hv : v ∈ D.P i) (w : V) :
    bil (F i) w (D.offset i v) = 0 := by rw [reflect,wipe h i hv,neg_zero]

lemma on_rows (D : Chart K V X ι) (R : U →ₗ[K] V) (hR : ∀ i v, R v ∈ D.P i) :
    D.rel.map D.tops ≤ LinearMap.ker (rows (D.commonRows R)) := by
  rintro _ ⟨F,hf,rfl⟩
  rw [LinearMap.mem_ker]
  funext u x
  have hs := hf.1 (D.offset none (R u)) (D.L x)
  rw [Fintype.sum_option,wipe hf none (hR none u),zero_add] at hs
  refine Eq.trans ?_ hs
  apply sum_congr rfl
  intro i _
  rw [replace_both hf _ (D.offset_mem _ _ (hR _ u)) (D.common _ _),
    D.off_edge,D.retract]
  rfl

end Chart

end BilinearMoments
end
