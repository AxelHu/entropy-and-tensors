import CountableCorner.Evaluation

/-! The entire distinguished slot, including infinitely many cyclic summands,
can be peeled off in a single multilinear map. -/
namespace CountableCorner
open Submodule Finset LayerCriterion
noncomputable section
variable {R X A W : Type*} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup A] [Module R A] [AddCommGroup W] [Module R W]
    {f : X →ₗ[R] A}
variable {ι : Type*} [DecidableEq ι] {i k : ι} {s : Finset ι} {T : Multi R ι X W}
namespace Atlas
variable (b : Atlas f) (h : Remains f (insert i s) T)

def piece (i : ι) (s : Finset ι) (T : Multi R ι X W) (x : ι → X) : W :=
  Finsupp.linearCombination R (b.eval i s T x) (b.c (x i))

include h
lemma linear_piece (x : ι → X) (k : ι) :
    ∃ D : X →ₗ[R] W, ∀ y, b.piece i s T (Function.update x k y) = D y := by
  by_cases e : k = i
  · subst k
    refine ⟨b.extend _ (b.eval_zero h x),fun y => ?_⟩
    rw [piece,Function.update_self,show b.eval i s T (Function.update x i y) =
        b.eval i s T x from funext fun j => congrArg T (b.at_same i s x j y)]
    rfl
  choose D d using b.eval_linear h e x
  refine ⟨Finsupp.linearCombination R D (b.c (x i)),fun y => ?_⟩
  simp only [piece,Function.update_of_ne (Ne.symm e),Finsupp.linearCombination_apply,Finsupp.sum,
    LinearMap.sum_apply,LinearMap.smul_apply,d]

def peel (h : Remains f (insert i s) T) : Multi R ι X W :=
  MultilinearMap.mk' (b.piece i s T)
    (fun x k a a' => by obtain ⟨D,d⟩ := b.linear_piece h x k; rw [d,d,d,map_add])
    (fun x k r a => by obtain ⟨D,d⟩ := b.linear_piece h x k; rw [d,d,map_smul])

lemma peel_slot : b.peel h ∈ Slot W (fun _ : ι => f) i :=
  fun x hx => b.killed _ (b.eval_zero h x) hx

end Atlas
end
end CountableCorner
