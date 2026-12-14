import WireMoments.Stencil
import Mathlib.Data.Fintype.BigOperators

/-! Each arm has one redundant equation. -/
namespace WireMoments
open Finset

variable {I K : Type*} [Fintype I] [AddCommGroup K]

theorem redundant (R P : Equiv.Perm I) (x v : I → K) :
    ∑ i, arm R P x v i = 0 := by
  unfold arm
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,Equiv.sum_comp P x,
    Equiv.sum_comp P (fun i => v (R i)),Equiv.sum_comp R v,sub_self,zero_add,sub_self]

theorem pivot (a : I) {R P : Equiv.Perm I} {x v : I → K}
    (h : ∀ i, i≠a → arm R P x v i = 0) : arm R P x v = 0 := by
  have p := redundant R P x v
  rw [sum_eq_single_of_mem a (mem_univ a) (fun i _ => h i)] at p
  funext i
  by_cases z : i=a
  · subst i
    exact p
  · exact h _ z

theorem pivot_eq (a : I) {R P : Equiv.Perm I} {x v y u : I → K}
    (h : ∀ i, i≠a → arm R P x v i = arm R P y u i) :
    arm R P (x-y) (v-u) = 0 := by
  apply pivot a
  intro i hi
  have w := sub_eq_zero.mpr (h i hi)
  calc
    _ = arm R P x v i - arm R P y u i := by
      simp only [arm, Pi.sub_apply]
      abel
    _ = 0 := w

end WireMoments
