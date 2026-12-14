import CatalyticCodes.GraphSplitSystems
import Mathlib.Tactic.FieldSimp

/-! # Recovering both graph factors from a monomial product identity -/

open scoped BigOperators
namespace CatalyticCodes.GraphFactorRecovery
open GraphCoefficients GraphIsometry GraphRigidity GraphFactors GraphSplitSystems GraphWeights

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] [∀ i, Fintype (G.neighborSet i)]
variable {A : V → Type*} [∀ i, Fintype (A i)] [∀ i, AddCommGroup (A i)]
variable {X Y : V → Type*}
variable (S : System G A) (f : ∀ i, X i × Y i ≃ A i)

/-- The conclusions of factor recovery once the product eigenbases have
been found. The scalars can be absorbed at any one vertex. -/
structure Recovery (U : (∀ i, X i) → ℂ) (W : (∀ i, Y i) → ℂ) where
  cross : CrossOrthogonal S f
  neighbor : ∀ i, ∃ j, G.Adj i j
  left : ∀ i, X i ≃ firstSub f i
  right : ∀ i, Y i ≃ secondSub f i
  translation : Words A
  labels : ∀ i x y, f i (x,y) = translation i + (left i x).val + (right i y).val
  firstScalar : ℂ
  secondScalar : ℂ
  scalar_ne : firstScalar ≠ 0 ∧ secondScalar ≠ 0
  firstWeight : ∀ i, X i → ℂ
  secondWeight : ∀ i, Y i → ℂ
  weight_ne : (∀ i x, firstWeight i x ≠ 0) ∧ (∀ i y, secondWeight i y ≠ 0)
  firstFormula : open Classical in ∀ x, U x =
      firstScalar * (∏ i, firstWeight i (x i)) *
        (firstSystem S f cross).amplitude (fun i => left i (x i))
  secondFormula : open Classical in ∀ y, W y =
      secondScalar * (∏ i, secondWeight i (y i)) *
        (secondSystem S f cross).amplitude (fun i => right i (y i))

/-- Complete reconstruction in product eigenbases: both factors are
nonzero local diagonal rescalings and relabelings of the graph states
of the recovered perfect orthogonal pairings. -/
noncomputable def recover_factors
    (girth : 5 ≤ G.egirth) (neighbor : ∀ i, ∃ j, G.Adj i j)
    (x₀ : ∀ i, X i) (y₀ : ∀ i, Y i)
    (κ : ∀ i, X i × Y i → ℂ) (hk : ∀ i x, κ i x ≠ 0)
    (U : (∀ i, X i) → ℂ) (W : (∀ i, Y i) → ℂ)
    (eq : ∀ w : (∀ i, X i × Y i), S.amplitude (fun i => f i (w i)) =
      (∏ i, κ i (w i)) * (U (fun i => (w i).1) * W (fun i => (w i).2))) :
    Recovery S f U W := by
  classical
  have hn (x : ∀ i, X i) (y : ∀ i, Y i) : U x * W y ≠ 0 := by
    intro h
    exact S.amplitude_ne_zero _ ((eq fun i => (x i,y i)).trans (by simp [h]))
  let cross : CrossOrthogonal S f := fun i j h a ha b hb =>
    mixed_orthogonality S f κ hk U W
      (fun x h => hn x y₀ (by simp [h])) (fun y h => hn x₀ y (by simp [h]))
      (fun i => (x₀ i,y₀ i)) eq h ha hb
  choose u v hsplit using fun i => label_equivalences S f cross neighbor i (x₀ i) (y₀ i)
  let t (i : V) := f i (x₀ i,y₀ i)
  let g (x : ∀ i, X i) := (firstSystem S f cross).amplitude (fun i => u i (x i))
  let h (y : ∀ i, Y i) := (secondSystem S f cross).amplitude (fun i => v i (y i))
  let c := S.amplitude t
  let d (i : V) (x : X i) (y : Y i) :=
    centreCharacter S t i ((u i x).val + (v i y).val) / κ i (x,y)
  have hd (i : V) (x : X i) (y : Y i) : d i x y ≠ 0 :=
    div_ne_zero ((AddChar.val_isUnit _ _).ne_zero) (hk i _)
  have hh (x : ∀ i, X i) (y : ∀ i, Y i) :
      U x * W y = c * g x * h y * ∏ i, d i (x i) (y i) := by
    let au (i : V) := u i (x i)
    let bv (i : V) := v i (y i)
    let w (i : V) : A i := (au i).val + (bv i).val
    have hor : (fun i => f i (x i,y i)) = t+w := by
      funext i
      change f i (x i,y i) = t i + ((au i).val + (bv i).val)
      rw [hsplit,add_assoc]
    have he := eq (fun i => (x i,y i))
    dsimp only at he
    rw [hor,amplitude_translate S girth,product_amplitude S f cross au bv] at he
    change c * (g x * h y) * (∏ i, centreCharacter S t i (w i)) =
      (∏ i, κ i (x i,y i)) * (U x * W y) at he
    have hkxy : (∏ i, κ i (x i,y i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => hk i _)
    simp only [d,Finset.prod_div_distrib]
    rw [← mul_div_assoc, eq_div_iff hkxy, mul_comm (U x * W y)]
    exact he.symm.trans (by ac_rfl)
  let c₁ := c * h y₀ / W y₀
  let c₂ := c * g x₀ / U x₀
  have hU₀ : U x₀ ≠ 0 := fun h => hn x₀ y₀ (by simp [h])
  have hW₀ : W y₀ ≠ 0 := fun h => hn x₀ y₀ (by simp [h])
  refine ⟨cross, neighbor, u, v, t, hsplit, c₁, c₂,
    ⟨div_ne_zero (mul_ne_zero (S.amplitude_ne_zero _) ((secondSystem S f cross).amplitude_ne_zero _)) hW₀,
      div_ne_zero (mul_ne_zero (S.amplitude_ne_zero _) ((firstSystem S f cross).amplitude_ne_zero _)) hU₀⟩,
    (fun i x => d i x (y₀ i)), (fun i y => d i (x₀ i) y),
    ⟨fun i x => hd i x _,fun i y => hd i _ y⟩, fun x => ?_, fun y => ?_⟩
  · change U x = c₁ * (∏ i, d i (x i) (y₀ i)) * g x
    unfold c₁
    have h := hh x y₀
    field_simp
    exact h.trans (by ac_rfl)
  · change W y = c₂ * (∏ i, d i (x₀ i) (y i)) * h y
    unfold c₂
    have hz := hh x₀ y
    field_simp
    exact (mul_comm _ _).trans (hz.trans (by ac_rfl))

end CatalyticCodes.GraphFactorRecovery

#print axioms CatalyticCodes.GraphFactorRecovery.recover_factors
