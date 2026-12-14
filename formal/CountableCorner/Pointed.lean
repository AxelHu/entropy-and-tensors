import CountableCorner.Spread

/-! Cyclic coordinates on the spread-out patch. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

open LayerCriterion
variable {A : Type u} [AddCommGroup A] [Module R A] {m : Ideal R} {p : R}

lemma pointed_atlas (P : PPoint m) (h : Axis m p) (pA : CP R A)
    {X : Type u} [AddCommGroup X] [Module R X] {f : X →ₗ[R] A} (sf : Function.Surjective f) :
    ∃ e, Off m e ∧ Nonempty (Atlas (e • f)) := by
  obtain ⟨e,V,n,q,t,s,k⟩ := spread P h pA
  let v (i : ℕ) := V (Finsupp.single i 1)
  have ev (c : Seq R) : Finsupp.linearCombination R v c = V c := by
    induction c using Finsupp.induction_linear with
    | zero => rw [map_zero,map_zero]
    | add x y g w => rw [map_add,map_add,g,w]
    | single i r =>
      rw [Finsupp.linearCombination_single]
      unfold v
      rw [←map_smul,Finsupp.smul_single,smul_eq_mul,mul_one]
  have criterion (i : ℕ) (r : R) : r • v i = 0 ↔ p^n i ∣ e*r := by
    unfold v
    rw [←map_smul,k,←mul_smul,Finsupp.smul_single,smul_eq_mul,mul_one]
    constructor
    · intro u
      simpa using u i
    intro u j
    by_cases g : i = j
    · subst j;simpa using u
    simp [g]
  have d : Chart e v := by
    refine ⟨fun i => t _,?_,?_⟩
    · intro y
      obtain ⟨x,hx⟩ := s y
      rw [←Finsupp.range_linearCombination]
      exact ⟨x,(ev x).trans hx⟩
    intro c hc i
    rw [ev,k] at hc
    exact (criterion _ _).mpr (hc i)
  refine ⟨e,q,d.atlas ?_ sf⟩
  intro i j
  rcases le_total (n i) (n j) with l|l
  · refine ⟨1,fun r hr => ?_,by simp⟩
    rw [mul_one,criterion]
    exact dvd_trans (pow_dvd_pow p l) ((criterion j _).mp hr)
  refine ⟨0,by simp,fun r hr => ?_⟩
  rw [sub_zero,mul_one,criterion]
  exact dvd_trans (pow_dvd_pow p l) ((criterion i _).mp hr)

end
end CountableCorner
