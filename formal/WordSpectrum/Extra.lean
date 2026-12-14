import WordSpectrum.Templates

/-! Suspension adds a scalar argument without changing the common input space convention. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {p d : ℕ} {X ι : Type} [AddCommGroup X]

def extra (f : (Fin d → X) → ZMod p) (x : Fin (d+1) → ZMod p × X) :=
  (x 0).1 * f (fun i => (x i.succ).2)

lemma extra_multi {f : (Fin d → X) → ZMod p} (hf : Multi f) :
    Multi (extra f) := by
  let tail := fun x : Fin (d+1) → ZMod p × X => fun i : Fin d => (x i.succ).2
  intro i x y z
  change (input i x (y+z) 0).1 * f (tail (input i x (y+z))) =
    (input i x y 0).1 * f (tail (input i x y)) + (input i x z 0).1 * f (tail (input i x z))
  cases i using Fin.cases with
  | zero =>
    have hh : ∀ u, tail (input 0 x u) = tail x := by
      intro u; funext j; simp [tail,input,Ne.symm (Fin.succ_ne_zero j)]
    simp [hh,input,add_mul]
  | succ i =>
    have hh : ∀ u, tail (input i.succ x u) = input i (tail x) (tail u) := by
      intro u; funext j; simp [tail,input,apply_ite Prod.snd]
    have ha : tail (y+z) = tail y + tail z := rfl
    simp only [hh,ha,hf i _ _ _,mul_add]
    simp [input]

def trim (p d : ℕ) (ι X : Type) [AddCommGroup X] :
    (Fin (d+1) → ι → ZMod p × X) →+ (ι → ZMod p) × (Fin d → ι → X) where
  toFun x := (fun j => (x 0 j).1,fun i j => (x i.succ j).2)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma trim_surj : Function.Surjective (trim p d ι X) := by
  rintro ⟨u,x⟩
  refine ⟨Fin.cons (α:=fun _ => ι → ZMod p × X) (fun j => (u j,0))
    (fun i j => (0,x i j)),?_⟩
  apply Prod.ext
  · funext j; simp [trim]
  · funext i j; simp [trim]

end WordSpectrum
