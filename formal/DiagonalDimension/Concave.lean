import DiagonalDimension.PairCondition

/-! Conditional entropy under isomorphic readings and arbitrary finite mixtures. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {Ω Γ Δ K X Y Z : Type*} [Fintype Ω] [Fintype Γ] [Fintype Δ]

lemma H_law (μ : Law Ω) (f : Ω → X) (ν : Law Γ) (g : Γ → X)
    (he : ∀ u : X → ℝ, mean μ (fun x => u (f x)) = mean ν (fun y => u (g y))) :
    μ.H f = ν.H g := by
  have hp (v : X) : prob μ f v = prob ν g v := by
    rw [←indicator,←indicator]
    exact he (fun y => if y = v then 1 else 0)
  rw [H_mean,H_mean]
  simp_rw [hp]
  exact he (fun y => -Real.log (prob ν g y))

lemma CE_law (μ : Law Ω) (k : Ω → K) (f : Ω → X) (ν : Law Γ) (l : Γ → K) (g : Γ → X)
    (he : ∀ u : K → X → ℝ, mean μ (fun x => u (k x) (f x)) =
      mean ν (fun y => u (l y) (g y))) :
    CE μ k f = CE ν l g := by
  exact congrArg₂ (· - ·)
    (H_law μ (finer k f) ν (finer l g) (fun u => he (fun a b => u (a,b))))
    (H_law μ k ν l (fun u => he (fun a _ => u a)))

lemma maps_var (ν : Ω → Law Γ) (i : Ω) :
    maps (joint ν) (ν i) (fun x => x i) :=
  fun f => expect_at (α:=fun _ : Ω => Γ) ν (fun _ => f) i

theorem conditional_mixture (μ : Law Ω) (ν : Ω → Law Γ)
    (k : Ω → Γ → K) (f : Ω → Γ → X) (ρ : Law Δ) (l : Δ → K) (g : Δ → X)
    (he : ∀ u : K → X → ℝ, mean μ (fun x => mean (ν x) (fun y => u (k x y) (f x y))) =
      mean ρ (fun z => u (l z) (g z))) :
    mean μ (fun x => CE (ν x) (k x) (f x)) ≤ CE ρ l g := by
  let k' (p : Ω × (Ω → Γ)) := k p.1 (p.2 p.1)
  let f' (p : Ω × (Ω → Γ)) := f p.1 (p.2 p.1)
  have h' : CE (indep μ (joint ν)) k' f' = CE ρ l g := by
    apply CE_law
    intro u
    rw [mean_indep μ (joint ν) (fun x z => u (k x (z x)) (f x (z x)))]
    refine Eq.trans ?_ (he u)
    exact mean_eq _ fun x _ => maps_var ν x (fun y => u (k x y) (f x y))
  rw [←h']
  refine le_trans ?_ (CE_coarse _ (finer Prod.fst k') k' f' (fun _ _ h => (Prod.mk.inj h).2))
  rw [CE_on_fst]
  exact (mean_eq μ fun x _ => ((maps_var ν x).ce (k x) (f x)).symm).le

end DiagonalDimension
