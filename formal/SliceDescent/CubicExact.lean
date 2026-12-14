import SliceDescent.CubicFlag

/-! Concatenating the variables of a trilinear array to give a cubic. -/
namespace SliceDescent.Cubic
open Finset Module
noncomputable section
variable {K J : Type*} [Field K] [Fintype J]

def access (i : Fin 3) (a : J) : Dual K (Fin 3 → J → K) :=
  (LinearMap.proj a : (J → K) →ₗ[K] K).comp
    (LinearMap.proj i : (Fin 3 → J → K) →ₗ[K] (J → K))

def array (T : (Fin 3 → J) → K) : Tri K (Fin 3 → J → K) :=
  ∑ u, T u • (access 0 (u 0)).smulRight
    ((access 1 (u 1)).smulRight (access 2 (u 2)))

lemma array_form (T : (Fin 3 → J) → K) (x : Fin 3 → J → K) :
    array T x x x = form T x := by
  simp only [array,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,
    smul_eq_mul,access,LinearMap.comp_apply,LinearMap.proj_apply,form,Fin.prod_univ_three,mul_assoc]

theorem upper (T : (Fin 3 → J) → K) : HasStrength (form T) J := by
  have e : (fun x => array T x x x) = form T := funext (array_form T)
  rw [← e]
  apply of_vanish _ (LinearMap.proj 0)
  intro x hx
  rw [array_form]
  apply sum_eq_zero
  intro u _
  rw [prod_eq_zero (mem_univ 0) (show x 0 (u 0) = 0 from congrFun hx _),mul_zero]

end
end SliceDescent.Cubic
