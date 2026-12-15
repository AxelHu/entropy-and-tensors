import DiagonalDimension.Spread

/-! A product of independent proposals, mixed over the old sample, preserves joint observations. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {Ω Γ J G K : Type*} [Fintype Ω] [Fintype Γ] [Fintype J] [DecidableEq J]
  [AddCommGroup G]

variable (μ : Law Ω) (ρ : Ω → J → Law Γ) (U : J → Ω → Γ → Ω)
    (c : Ω → K) (P : Ω → G) (Y : Ω → J → Γ → G)

structure Stable : Prop where
  average : ∀ i (f : Ω → ℝ), mean μ (fun x => mean (ρ x i) (fun y => f (U i x y))) = mean μ f
  fixed : ∀ i x y, 0 < (ρ x i).p y → c (U i x y) = c x
  effect : ∀ i x y, 0 < (ρ x i).p y → P (U i x y) = P x + Y x i y
  same : ∀ i x y, 0 < (ρ x i).p y → ρ (U i x y) = ρ x
  apart : ∀ i x y, 0 < (ρ x i).p y → ∀ j, j ≠ i → Y (U i x y) j = Y x j

variable {μ ρ U c P Y}

theorem Stable.mix (h : Stable μ ρ U c P Y) (s : Finset J) (f : K → G → ℝ) :
    mean μ (fun x => mean (joint (ρ x)) (fun z => f (c x) (P x + tally (Y x) s z))) =
    mean μ (fun x => f (c x) (P x)) := by
  induction s using Finset.induction_on with
  | empty => simp [tally]
  | @insert i s hi ih =>
    let F (x : Ω) := mean (joint (ρ x)) (fun z => f (c x) (P x + tally (Y x) s z))
    refine Eq.trans ?_ (Eq.trans (h.average i F) ih)
    refine mean_eq _ fun x _ => ?_
    refine Eq.trans ((single_update (ρ x) i) (fun z => f (c x)
      (P x + tally (Y x) (insert i s) z))).symm ?_
    have e := tally_new (Y x) s i hi
    have he (x' : (J → Γ) × Γ) := congrFun e x'
    simp only [he,join]
    refine (mean_indep _ _ (fun w y => f (c x) (P x + (tally (Y x) s w + Y x i y)))).trans ?_
    rw [mean_mul]
    refine mean_eq _ fun y hy => ?_
    have ht (z : J → Γ) : tally (Y (U i x y)) s z = tally (Y x) s z :=
      sum_congr rfl fun j hj => congrFun (h.apart i x y hy j (fun h' => hi (h' ▸ hj))) (z j)
    unfold F
    rw [h.fixed i x y hy,h.same i x y hy,h.effect i x y hy]
    refine mean_eq _ fun z _ => ?_
    rw [ht,add_comm (tally _ _ _),add_assoc]

end DiagonalDimension
