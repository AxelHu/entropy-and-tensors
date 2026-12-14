import WordSpectrum.Templates
import Mathlib.LinearAlgebra.Multilinear.Basic

/-! Expanding a separately additive function on a free common input in ordered coordinates. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {k N : ℕ} {I A : Type} [AddCommGroup A] [Module (ZMod N) A]
    {f : (Fin k → I → ZMod N) → A}

def coordinateMap (hf : Multi f) : MultilinearMap (ZMod N) (fun _ : Fin k => I → ZMod N) A :=
  let h := fun (x : Fin k → I → ZMod N) (i : Fin k) => packHom
    (fun v => f (Function.update x i v)) (by
      intro y z
      have e (v : I → ZMod N) : Function.update x i v = input i x (fun _ => v) := by
        funext j;simp [Function.update_apply,input,eq_comm]
      simp only [e]
      exact hf i x (fun _ => y) (fun _ => z))
  MultilinearMap.mk' f (fun x i y z => map_add (h x i) y z)
    (fun x i c y => ZMod.map_smul (h x i) c y)

variable [Fintype I] [DecidableEq I]

def basisPoint (N : ℕ) (j : Fin k → I) : Fin k → I → ZMod N :=
  fun i => Pi.single (j i) 1

lemma coordinates (hf : Multi f) (x : Fin k → I → ZMod N) :
    f x = ∑ j : Fin k → I, (∏ i, x i (j i)) • f (basisPoint N j) := by
  let L := coordinateMap hf
  let v (i : Fin k) (j : I) : I → ZMod N := x i j • (Pi.single j 1 : I → ZMod N)
  have hx : (fun i => ∑ j, v i j) = x := by
    funext i j
    simp [v,Finset.sum_apply,Pi.single_apply]
  change L x = _
  have he := L.map_sum (α:=fun _ => I) v
  rw [hx] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro j _
  exact L.map_smul_univ (fun i => x i (j i)) (basisPoint N j)

end WordSpectrum
