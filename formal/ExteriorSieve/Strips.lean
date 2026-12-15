import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic


/-! Work dually. A quotient represents a subspace of the dual; its exterior power
is the space of alternating forms that factor through this quotient. -/

noncomputable section
namespace ExteriorSieve
open Finset Function Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

abbrev Alt (K V : Type) [Field K] [AddCommGroup V] [Module K V] (h : ℕ) :=
  V [⋀^Fin h]→ₗ[K] K

def pull (g : V →ₗ[K] W) (h : ℕ) : Alt K W h →ₗ[K] Alt K V h where
  toFun f := f.compLinearMap g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pull_inj (g : V →ₗ[K] W) (hg : Surjective g) (h : ℕ) :
    Injective (pull g h) := by
  intro f f' e
  refine AlternatingMap.ext ?_
  intro x
  choose y hy using fun i => hg (x i)
  have hx : g ∘ y = x := funext hy
  rw [← hx]
  exact congrArg (fun t => t y) e

def strip (H : Submodule K V) (h : ℕ) : Submodule K (Alt K V h) :=
  LinearMap.range (pull H.mkQ h)

def cod (H : Submodule K V) := finrank K (V ⧸ H)

lemma rank_alt [FiniteDimensional K V] :
    finrank K (Alt K V h) = (finrank K V).choose h := by
  rw [show finrank K (Alt K V h) = finrank K ((⋀[K]^h V) →ₗ[K] K) from
    exteriorPower.alternatingMapLinearEquiv.finrank_eq, finrank_linearMap,
    exteriorPower.finrank_eq, finrank_self, mul_one]

lemma rank_strip [FiniteDimensional K V] (H : Submodule K V) :
    finrank K (strip H h) = (cod H).choose h := by
  rw [strip, LinearMap.finrank_range_of_inj (pull_inj _ H.mkQ_surjective _),rank_alt]
  rfl

instance alt_finite [FiniteDimensional K V] : FiniteDimensional K (Alt K V h) :=
  (exteriorPower.alternatingMapLinearEquiv (R := K) (n := h) (M := V) (N := K)).symm.finiteDimensional

omit [AddCommGroup V] in
lemma cons_tail (x : Fin (h+1) → V) :
    Matrix.vecCons (x 0) (fun i => x i.succ) = x := by
  funext i
  cases i using Fin.cases <;> simp

lemma tail_zero (f : Alt K V (h+2)) (x y : V) (hy : f.curryLeft y = 0) :
    (f.curryLeft x).curryLeft y = 0 := by
  have t := f.curryLeft_same (x+y)
  rw [map_add f.curryLeft, hy,add_zero,map_add, f.curryLeft_same, zero_add] at t
  exact t

lemma agree (f : Alt K V (h+1)) (g : V →ₗ[K] W)
    (kill : LinearMap.ker g ≤ LinearMap.ker f.curryLeft) (x y : Fin (h+1) → V)
    (e : ∀ i, g (x i) = g (y i)) : f x = f y := by
  induction h <;> (
    have eq : f.curryLeft (x 0) = f.curryLeft (y 0) := by
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact kill (by rw [LinearMap.mem_ker,map_sub,e,sub_self])
    rw [←cons_tail x,←cons_tail y,←AlternatingMap.curryLeft_apply_apply,
      ←AlternatingMap.curryLeft_apply_apply,eq])
  · congr 1;ext i;exact Fin.elim0 i
  case succ h ih =>
    exact ih (f.curryLeft (y 0)) (fun t ht => tail_zero f _ _ (kill ht))
      _ _ (fun i => e i.succ)

lemma pull_range (g : V →ₗ[K] W) (hg : Surjective g) (f : Alt K V (h+1)) :
    f ∈ LinearMap.range (pull g _) ↔ LinearMap.ker g ≤ LinearMap.ker f.curryLeft := by
  constructor
  · rintro ⟨b,rfl⟩ x hx
    change (b.compLinearMap g).curryLeft x = 0
    rw [AlternatingMap.curryLeft_compLinearMap,LinearMap.mem_ker.mp hx,map_zero]
    rfl
  intro h₀
  obtain ⟨j,hj⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hg)
  refine ⟨f.compLinearMap j,AlternatingMap.ext fun x => agree f g h₀ _ _ ?_⟩
  intro i
  exact DFunLike.congr_fun hj (g (x i))

lemma in_strip {H : Submodule K V} {f : Alt K V (h+1)} :
    f ∈ strip H _ ↔ H ≤ LinearMap.ker f.curryLeft := by
  rw [strip,pull_range H.mkQ H.mkQ_surjective,Submodule.ker_mkQ]

lemma factor {H : Submodule K V} {f : Alt K V (h+1)}
    (hf : f ∈ strip H _) (x : V) : f.curryLeft x ∈ strip H h := by
  obtain ⟨b,rfl⟩ := hf
  change (b.compLinearMap H.mkQ).curryLeft x ∈ strip H h
  rw [AlternatingMap.curryLeft_compLinearMap]
  exact ⟨_,rfl⟩

lemma height [FiniteDimensional K V] {H : Submodule K V} {f : Alt K V h}
    (hf : f ∈ strip H h) (ne : f ≠ 0) : h ≤ cod H := by
  by_contra! lt
  have z : finrank K (strip H h) = 0 := (rank_strip H).trans (Nat.choose_eq_zero_of_lt lt)
  exact ne (show f = 0 from by rwa [Submodule.finrank_eq_zero.mp z,Submodule.mem_bot] at hf)

end ExteriorSieve
end
