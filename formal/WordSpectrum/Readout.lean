import WordSpectrum.Paths
import WordSpectrum.Coordinates

/-! A linear reading of the top corner evaluates an arbitrary multilinear form. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

open scoped commutatorElement
variable {k n N : ℕ} {I A : Type} [AddCommGroup A] [Module (ZMod N) A]
    [Fintype I] [DecidableEq I] {f : (Fin k → I → ZMod N) → A}

def reading (f : (Fin k → I → ZMod N) → A) : Board k I (ZMod N) →+ A :=
  packHom (fun U => ∑ j : Fin k → I, U 0 (Fin.last k) j • f (basisPoint N j))
    (fun U V => by simp only [Matrix.add_apply,Pi.add_apply,add_smul,Finset.sum_add_distrib])

lemma read_chain (hf : Multi f) (x : Fin k → I → ZMod N) :
    reading f (chain (stripe k ∘ x)) = f x := by
  let v : Fin k → Fin k → (Fin k → I) → ZMod N := fun i l j => x i (j l)
  change (∑ j, chain (edge ∘ v) 0 (Fin.last k) j • f (basisPoint N j)) = f x
  rw [edge_product]
  simp only [Finset.prod_apply]
  exact (coordinates hf x).symm

lemma read_symbol (hf : Multi f) (c : Symbol k) (x : Fin k → I → ZMod N) :
    reading f (applySymbol c chain (stripe k ∘ x)) = applySymbol c f x := by
  simp only [applySymbol,map_sum,map_zsmul]
  apply Finset.sum_congr rfl
  intro σ _
  exact congrArg (fun a => c σ • a) (read_chain hf (x ∘ σ))

variable [NeZero N] {F : (Fin (n+1) → I → ZMod N) → A}

def sense (F : (Fin (n+1) → I → ZMod N) → A)
    (g : pathGroup (n+1) I (ZMod N)) := reading F (delta g.val)

lemma sense_sensor (F : (Fin (n+1) → I → ZMod N) → A) : Sensor n (sense F) :=
  upper.sensor (reading F) path_upper

lemma sense_nested (hf : Multi F)
    (x : Fin (n+1) → pathGroup (n+1) I (ZMod N)) :
    sense F (nest n x) = applySymbol (dynkin n) F (readLabel ∘ x) := by
  rw [sense,top_bracket path_upper x (stripe (n+1) ∘ readLabel ∘ x) (fun i => label_ok _)]
  exact read_symbol hf _ _

end WordSpectrum
