import TwinFiltration.Tower
import Mathlib.LinearAlgebra.Multilinear.Basic

/-! Coordinatewise descent for an arbitrary finite product. -/
namespace TwinFiltration.Tensor
open LayerPacking Submodule
open Function
noncomputable section
variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, AddCommGroup (X i)]
  {W : Type*} [AddCommGroup W] {p m l d t u e n : ℕ}
  {T : MultilinearMap ℤ X W} {U : ∀ i, Submodule ℤ (X i)} {x y : ∀ i, X i}

open SlidingPencil MixedSubstitution

variable [DecidableEq ι]

omit [∀ i, AddCommGroup (X i)] [AddCommGroup W] in
lemma unchanged {P : ∀ i, X i → Prop} {f : (∀ i, X i) → W}
    (hx : ∀ i, P i (x i)) (hy : ∀ i, P i (y i))
    (h : ∀ z, (∀ i, P i (z i)) → ∀ i a, P i a → f z = f (update z i a)) :
    f x = f y := by
  suffices ∀ s : Finset ι, ∀ z, (∀ i, P i (z i)) → (∀ i ∉ s, z i = y i) → f z = f y from
    this Finset.univ x hx (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro z _ hz
    exact congrArg f (funext fun i => hz i (by simp))
  | @insert i s _ ih =>
    intro z h₀ hz
    refine (h z h₀ i (y i) (hy i)).trans (ih _ ?_ ?_)
    · intro j
      by_cases e : j = i
      · subst j;simpa using hy i
      simpa [e] using h₀ j
    · intro j hj
      by_cases e : j = i
      · subst j;simp
      simpa [e] using hz j (by simp [hj,e])

omit [Fintype ι] in
lemma coord (T : MultilinearMap ℤ X W) (x : ∀ i, X i)
    (i : ι) (a : ℕ) (v : X i) :
    T (update x i (a • v)) = a • T (update x i v) := by
  simpa only [natCast_zsmul] using T.map_update_smul x i (a:ℤ) v

omit [DecidableEq ι] in
lemma all_scale (T : MultilinearMap ℤ X W) (x : ∀ i, X i) (p m : ℕ) :
    T (fun i => p^m • x i) = p^(m*Fintype.card ι) • T x := by
  simpa only [natCast_zsmul,Finset.prod_const,Finset.card_univ,
    ← Nat.cast_pow,←pow_mul] using T.map_smul_univ (fun _ => ((p^m:ℕ):ℤ)) x

omit [Fintype ι] in
lemma powered (T : MultilinearMap ℤ X W) (x : ∀ i, X i)
    (i : ι) (a : ℕ) (h : a • x i = 0) : a • T x = 0 := by
  simpa only [coord,update_eq_self] using
    (T.map_coord_zero (m:=update x i (a • x i)) i (by rw [update_self,h]))

lemma plain (T : MultilinearMap ℤ X W) (a : ℕ)
    (h : ∀ i, a • x i = a • y i) : a • T x = a • T y := by
  refine unchanged (P:=fun i v => a • v = a • y i) (f:=fun z => a • T z)
    h (fun _ => rfl) ?_
  intro z hz i v hv
  calc
    _ = T (update z i (a • z i)) := by rw [coord,update_eq_self]
    _ = _ := by rw [hz,hv.symm,coord]

end
end TwinFiltration.Tensor
