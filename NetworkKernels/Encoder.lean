import NetworkKernels.Linear
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Linear encoders on the full product of incoming spaces -/
namespace NetworkKernels

variable {K V W U : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U] {J : Type*}

lemma factor_map (f : V →ₗ[K] W) (g : V →ₗ[K] U) (h : f.ker ≤ g.ker) :
    ∃ r : W →ₗ[K] U, ∀ x : V, r (f x) = g x := by
  let s : f.range →ₗ[K] U := (f.ker.liftQ g h).comp f.quotKerEquivRange.symm.toLinearMap
  obtain ⟨r,hr⟩ := s.exists_extend
  refine ⟨r,fun x => ?_⟩
  let y : f.range := ⟨f x, x, rfl⟩
  calc
    r (f x) = s y := DFunLike.congr_fun hr y
    _ = g x := by
      change (f.ker.liftQ g h) (f.quotKerEquivRange.symm ⟨f x, _⟩) = _
      rw [LinearMap.quotKerEquivRange_symm_apply_image]
      rfl

theorem local_encoder (B : J → Submodule K V) (T : Submodule K V)
    (h : (⨅ j, B j) ≤ T) :
    ∃ r : (∀ j, V ⧸ B j) →ₗ[K] V ⧸ T,
      ∀ x : V, r (fun j => (B j).mkQ x) = T.mkQ x := by
  apply factor_map (LinearMap.pi (fun j => (B j).mkQ)) T.mkQ
  simpa only [LinearMap.ker_pi, Submodule.ker_mkQ] using h

lemma index_card (T : Submodule K V) :
    T.toAddSubgroup.index = Nat.card (V ⧸ T) := T.toAddSubgroup.index_eq_card

theorem source_bijection [Finite V] [Fintype J] (B : J → Submodule K V)
    (h : (⨅ j, B j) = ⊥) (h' : (∏ j, (B j).toAddSubgroup.index) = Nat.card V) :
    Function.Bijective (fun (x : V) (j : J) => (B j).mkQ x) := by
  haveI (j : J) : Finite (V ⧸ B j) := Finite.of_surjective _ (B j).mkQ_surjective
  apply (Nat.bijective_iff_injective_and_card _).mpr
  constructor
  · apply (LinearMap.ker_eq_bot (f := LinearMap.pi (fun j => (B j).mkQ))).mp
    simpa only [LinearMap.ker_pi, Submodule.ker_mkQ] using h
  · rw [Nat.card_pi]
    simp_rw [index_card] at h'
    exact h'.symm

end NetworkKernels
