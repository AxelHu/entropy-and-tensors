import DiagonalDimension.Chain

/-! Transport of joint statistics by a common finite sample, including changes of word length. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {Ω Γ K X Y Z : Type*} [Fintype Ω] [Fintype Γ]

def maps (μ : Law Ω) (ν : Law Γ) (u : Ω → Γ) :=
  ∀ f : Γ → ℝ, mean μ (fun x => f (u x)) = mean ν f

lemma indicator (μ : Law Ω) (f : Ω → X) (z : X) :
    mean μ (fun x => if f x = z then 1 else 0) = prob μ f z := by
  simp [mean,prob,mass,mul_ite,sum_filter]

namespace maps
variable {μ : Law Ω} {ν : Law Γ} {u : Ω → Γ} (hu : maps μ ν u)

include hu

lemma prob_map (f : Γ → X) (z : X) : prob μ (fun x => f (u x)) z = prob ν f z := by
  rw [←indicator,←indicator]
  exact hu (fun x => if f x = z then 1 else 0)

lemma entropy (f : Γ → X) : μ.H (fun x => f (u x)) = ν.H f := by
  rw [H_mean,H_mean]
  simp_rw [hu.prob_map f]
  exact hu (fun x => -Real.log (prob ν f (f x)))

lemma ce (k : Γ → K) (f : Γ → X) :
    CE μ (fun x => k (u x)) (fun x => f (u x)) = CE ν k f := by
  rw [CE,CE,hu.entropy]
  exact congrArg (· - ν.H k) (hu.entropy (finer k f))

lemma action {Δ : Type*} [Fintype Δ] {ρ : Law Δ} {v : Γ → Δ} (hv : maps ν ρ v) :
    maps μ ρ (fun x => v (u x)) := by
  intro f
  exact (hu fun y => f (v y)).trans (hv f)

lemma positive {x : Ω} (hx : 0 < μ.p x) : 0 < ν.p (u x) := by
  have h := hu.prob_map id (u x)
  have hs : cell id (u x) = {u x} := by ext; simp
  change prob μ (fun x => id (u x)) (u x) = ν.mass (cell id (u x)) at h
  rw [hs,mass,sum_singleton] at h
  exact (prob_pos μ (fun x => id (u x)) hx).trans_eq h

end maps

variable (μ : Law Ω) (ν : Law Γ)

lemma maps_fst : maps (indep μ ν) μ Prod.fst := by
  intro f
  simpa using mean_indep μ ν (fun x _ => f x)

lemma maps_snd : maps (indep μ ν) ν Prod.snd := by
  intro f
  simpa using mean_indep μ ν (fun _ y => f y)

lemma maps_symm : maps (indep μ ν) (indep ν μ) Prod.swap := by
  intro f
  exact (mean_indep μ ν (fun x y => f (y,x))).trans ((mean_mul μ ν
    (fun x y => f (y,x))).trans (mean_indep ν μ (fun y x => f (y,x))).symm)

lemma maps_pair {Δ Λ : Type*} [Fintype Δ] [Fintype Λ]
    {ρ : Law Δ} {σ : Law Λ} {u : Ω → Δ} {v : Γ → Λ} (hu : maps μ ρ u) (hv : maps ν σ v) :
    maps (indep μ ν) (indep ρ σ) (fun w => (u w.1,v w.2)) := by
  intro f
  rw [mean_indep μ ν (fun x y => f (u x,v y)),mean_indep ρ σ (fun x y => f (x,y))]
  simp_rw [fun x => hv (fun y => f (u x,y))]
  exact hu (fun w => mean σ (fun y => f (w,y)))

lemma maps_equiv (e : Ω ≃ Γ) (he : ∀ x, μ.p x = ν.p (e x)) : maps μ ν e := by
  intro f
  simpa only [mean,he] using (Equiv.sum_comp e (fun y => ν.p y * f y))

lemma maps_id : maps μ μ id := fun _ => rfl

end DiagonalDimension
