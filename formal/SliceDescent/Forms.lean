import SliceDescent.Box
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! Common array conventions. Kept independent of both the
simple-extension upper bound and the cyclic covering theorem. -/
namespace SliceDescent
open Finset Module
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {J : Type*} [Fintype J] {d : ℕ}
variable {I : Type*} [Fintype I] [DecidableEq I]

def form (C : (Fin d → J) → K) (x : Fin d → J → K) :=
  ∑ u : Fin d → J, C u * ∏ i, x i (u i)

def extend (L : Type*) [Field L] [Algebra K L] (C : (Fin d → J) → K) (x : Fin d → J → L) :=
  ∑ u : Fin d → J, C u • ∏ i, x i (u i)

lemma extend_zero [NeZero d] (C : (Fin d → J) → K) : extend L C 0 = 0 := by
  simp [extend,zero_pow (NeZero.ne d)]

lemma form_zero [NeZero d] (C : (Fin d → J) → K) : form C 0 = 0 := by
  simp [form,zero_pow (NeZero.ne d)]

lemma ker_cost {V W : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    [AddCommGroup W] [Module L W] [FiniteDimensional L W] (g : V →ₗ[L] W) :
    cod (LinearMap.ker g) ≤ finrank L W := by
  have h := g.finrank_range_add_finrank_ker
  have hh := (LinearMap.range g).finrank_le
  unfold cod
  omega

lemma one_slot {V : Type*} [AddCommGroup V] [Module K V] {W : Type*} [Zero W]
    {T : (I → V) → W} (p : I) (h : ∀ x : I → V, x p = 0 → T x = 0) :
    sr K T ≤ finrank K V := by
  let B := fun i => if i = p then (⊥ : Submodule K V) else ⊤
  have hv : Vanish T B := by
    intro x hx
    exact h _ (by simpa [B] using hx p)
  apply (sr_le hv).trans
  rw [bill,sum_eq_single_of_mem p (mem_univ _)]
  · exact cod_le _
  · intro i _ hi; rw [show B i = ⊤ by simp [B,hi]]; simp [cod]

end
end SliceDescent
