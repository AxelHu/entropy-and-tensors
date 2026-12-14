import CountableCorner.Cyclic

/-! Soft comparisons between cyclic summands. The cuts need not be linear;
only their evaluations against compatible maps are linear. -/
namespace CountableCorner
open Submodule Finset LayerCriterion
noncomputable section
variable {R X A W : Type*} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup A] [Module R A] [AddCommGroup W] [Module R W]
    {f : X →ₗ[R] A}

namespace Atlas
variable (b : Atlas f) (j : ℕ)

def cut (x : X) : X :=
  x - Finsupp.linearCombination R (fun l => b.t j l • b.u l) (b.c x)

lemma short {r : R} (hr : r • f (b.u j) = 0) (x : X) :
    r • f (b.cut j x) = 0 := by
  rw [cut,map_sub,← b.synth x]
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,
    ←Finset.sum_sub_distrib,Finset.smul_sum]
  apply Finset.sum_eq_zero
  intro l hl
  rw [←smul_sub,smul_comm r,show f (b.u l) - b.t j l • f (b.u l) =
    (1-b.t j l) • f (b.u l) by rw [sub_smul,one_smul],←mul_smul r,b.residual j l r hr,smul_zero]

lemma linear (L : X →ₗ[R] W)
    (h : ∀ (r : R) x, r • f (b.u j) = 0 → r • f x = 0 → r • L x = 0) :
    ∃ D : X →ₗ[R] W, ∀ x, L (b.cut j x) = D x := by
  let v := fun l => b.t j l • L (b.u l)
  have hv : ∀ l (r : R), r • f (b.u l) = 0 → r • v l = 0 := by
    intro l r hr
    unfold v
    rw [←mul_smul]
    exact h _ _ (b.cross j l r hr) (by rw [mul_comm,mul_smul,hr,smul_zero])
  refine ⟨L - b.extend v hv, fun x => ?_⟩
  simp only [cut,map_sub,LinearMap.sub_apply,extend,LinearMap.coe_mk,AddHom.coe_mk,
    Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,v]

lemma unchanged (L : X →ₗ[R] W) {r : R} {x : X} (hx : r • f x = 0)
    (h : ∀ (s : R) y, r ∣ s → s • f (b.u j) = 0 → s • f y = 0 → s • L y = 0) :
    r • L (b.cut j x) = r • L x := by
  simp only [cut,Finsupp.linearCombination_apply,Finsupp.sum,map_sub,map_sum,map_smul,
    smul_sub,Finset.smul_sum]
  rw [sub_eq_self]
  apply Finset.sum_eq_zero
  intro l hl
  rw [←mul_smul,←mul_smul]
  have a := b.coords hx l
  exact h _ _ (dvd_mul_of_dvd_left (dvd_mul_right r _) _) (b.cross j l _ a)
    (by rw [mul_comm,mul_smul,a,smul_zero])

end Atlas
end
end CountableCorner
