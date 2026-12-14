import LayerCriterion.Layers
import Mathlib.LinearAlgebra.PiTensorProduct

/-! The canonical corner of quotient maps on a tensor product. -/
namespace LayerCriterion
open Submodule Finset PiTensorProduct
noncomputable section
variable {R : Type*} [CommRing R]
variable {ι : Type*} {X A : ι → Type*} {W : Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [AddCommGroup W] [Module R W]
variable (f : ∀ i, X i →ₗ[R] A i)

/-- Tensors killed by passing to the indicated quotient in position i. -/
def port (i : ι) : Submodule R (PiTensorProduct R X) :=
  span R {u | ∃ x, f i (x i) = 0 ∧ u = tprod R x}

/-- Tests of arbitrary scalar height, not just the tensor product of the kernels. -/
def gates : Submodule R (PiTensorProduct R X) :=
  span R {u | ∃ r : R, ∃ x : ∀ i, X i, (∀ i, r • f i (x i) = 0) ∧ u = r • tprod R x}

abbrev Ports := (i : ι) → (PiTensorProduct R X) ⧸ port f i

def corner : PiTensorProduct R X →ₗ[R] Ports f :=
  LinearMap.pi (fun i => (port f i).mkQ)

lemma corner_kernel {u : PiTensorProduct R X} :
    u ∈ (corner f).ker ↔ ∀ i, u ∈ port f i := by
  rw [LinearMap.mem_ker,funext_iff]
  exact forall_congr' fun i => Submodule.Quotient.mk_eq_zero _

lemma gates_le : gates f ≤ (corner f).ker := by
  classical
  apply Submodule.span_le.mpr
  rintro _ ⟨r,x,hx,rfl⟩
  rw [SetLike.mem_coe, corner_kernel]
  intro i
  apply subset_span
  exact ⟨Function.update x i (r • x i),by rw [Function.update_self,map_smul,hx],
    by rw [(tprod R).map_update_smul,Function.update_eq_self]⟩

lemma slot_kernel (i : ι) {T : MultilinearMap R X W} :
    T ∈ Slot W f i ↔ port f i ≤ (lift T).ker := by
  unfold port
  rw [Submodule.span_le]
  constructor
  · rintro h _ ⟨x,hx,rfl⟩
    change lift T (tprod R x) = 0
    rw [lift.tprod,h x hx]
  · intro h x hx
    rw [← lift.tprod]
    exact h ⟨x,hx,rfl⟩

lemma layer_kernel {T : MultilinearMap R X W} :
    Layer f T ↔ gates f ≤ (lift T).ker := by
  unfold gates
  rw [Submodule.span_le]
  constructor
  · rintro h _ ⟨r,x,hx,rfl⟩
    change lift T (r • tprod R x) = 0
    rw [map_smul,lift.tprod,h r x hx]
  · intro h r x hx
    rw [← lift.tprod,← map_smul]
    exact h ⟨r,x,hx,rfl⟩

end
end LayerCriterion
