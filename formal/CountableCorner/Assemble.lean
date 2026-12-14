import CountableCorner.Peeling
import CountableCorner.Telescoping

/-! Assemble the multilinear criterion for compatible cyclic coordinates. -/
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

lemma step (hi : i ∉ s) : Remains f s (T - b.peel h) := by
  intro r x hr
  let w := Finsupp.linearCombination R b.u (b.c (x i))
  have e : r • T (Function.update x i (x i - w)) = 0 := by
    apply h
    intro k hk
    rcases mem_insert.mp hk with rfl|u
    · rw [Function.update_self,map_sub,show f w = f (x _) from b.synth _,sub_self,smul_zero]
    rw [Function.update_of_ne (show k ≠ i from fun z => hi (z ▸ u))];exact hr k u
  rw [T.map_update_sub,Function.update_eq_self,smul_sub,sub_eq_zero] at e
  rw [MultilinearMap.sub_apply,smul_sub,sub_eq_zero,e]
  change r • T.toLinearMap x i w = r • b.piece i s T x
  simp only [w,piece,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,
    Finset.smul_sum,MultilinearMap.toLinearMap_apply,eval]
  apply sum_congr rfl
  intro j hj
  rw [smul_comm r,smul_comm r,b.telescope h hi x hr j s (Subset.refl _)]

omit h
include b
lemma assemble (u : Remains f s T) : T ∈ Slices W (fun _ => f) := by
  induction s using Finset.induction_on generalizing T with
  | empty =>
    have t : T = 0 := by
      ext x
      simpa using u 1 x (by simp)
    rw [t]; exact zero_mem _
  | @insert i s hi ih =>
    have l := ih (b.step u hi)
    have z : b.peel u ∈ Slices W (fun _ => f) :=
      mem_iSup_of_mem (p := Slot W (fun _ => f)) i (b.peel_slot u)
    simpa using add_mem l z

end Atlas

theorem atlas_slices [Finite ι] (b : Atlas f) (ht : Layer (fun _ => f) T) :
    T ∈ Slices W (fun _ => f) := by
  letI := Fintype.ofFinite ι
  exact b.assemble (s := univ) fun r x hx => ht r x fun k => hx k (mem_univ _)

end
end CountableCorner
