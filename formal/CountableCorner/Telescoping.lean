import CountableCorner.Evaluation

/-! Change one axis at a time, using the layer condition at a *multiple*
of the scalar tested on the remaining axes. -/
namespace CountableCorner
open Submodule Finset LayerCriterion
noncomputable section
variable {R X A W : Type*} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup A] [Module R A] [AddCommGroup W] [Module R W]
    {f : X →ₗ[R] A}
variable {ι : Type*} [DecidableEq ι] {i k : ι} {s : Finset ι} {T : Multi R ι X W}
namespace Atlas
variable (b : Atlas f) (h : Remains f (insert i s) T)
include h

lemma telescope (hi : i ∉ s) {r : R} (x : ι → X) (hr : ∀ k ∈ s, r • f (x k) = 0)
    (j : ℕ) (u : Finset ι) (us : u ⊆ s) :
    r • T (b.atAxis i u x j) = r • T (Function.update x i (b.u j)) := by
  induction u using Finset.induction_on with
  | empty =>
    simp only [atAxis, notMem_empty, if_false]
  | @insert k u ku ih =>
    have ks := us (mem_insert_self k u)
    have ki : k ≠ i := fun e => hi (e ▸ ks)
    have un := (insert_subset_iff.mp us).2
    let y := b.atAxis i u x j
    have yk : y k = x k := by simp [y,atAxis,ki,ku]
    have cutk : b.atAxis i (insert k u) x j = Function.update y k (b.cut j (x k)) := by
      funext l
      by_cases e : l = k
      · subst l; simp [atAxis,ki]
      by_cases z : l = i
      · subst l; simp [y,atAxis,Ne.symm ki]
      simp [y,atAxis,e,z]
    have eq : r • T.toLinearMap y k (b.cut j (x k)) = r • T.toLinearMap y k (x k) := by
      apply b.unchanged _ _ (hr k ks)
      intro a w d ha hw
      apply h
      intro l hl
      by_cases e : l = k
      · subst l; simpa using hw
      rw [Function.update_of_ne e]
      by_cases z : l ∈ insert i u
      · exact b.at_zero _ _ _ ha l z
      have li : l ≠ i := fun a => z (mem_insert.mpr (Or.inl a))
      have lu : l ∉ u := fun a => z (mem_insert.mpr (Or.inr a))
      have ls := (mem_insert.mp hl).resolve_left li
      obtain ⟨b',rfl⟩ := d
      rw [mul_comm,mul_smul,show y l = x l by simp [y,atAxis,li,lu],hr l ls,smul_zero]
    rw [cutk,←ih un]
    rw [MultilinearMap.toLinearMap_apply,MultilinearMap.toLinearMap_apply,←yk,
        Function.update_eq_self] at eq
    simpa only [yk] using eq

end Atlas
end
end CountableCorner
