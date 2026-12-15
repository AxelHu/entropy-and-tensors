import DiagonalDimension.Chain

/-! Entropy monotonicity on support and after revealing auxiliary data. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {Ω Γ K X Y Z : Type*} [Fintype Ω] [Fintype Γ]

lemma CE_zero_on (μ : Law Ω) (g : Ω → X) (f : Ω → Y)
    (he : ∀ x y, 0 < μ.p x → 0 < μ.p y → g x = g y → f x = f y) : CE μ g f = 0 := by
  rw [CE,sub_eq_zero]
  exact H_equiv _ fun x y hx hy =>
    ⟨fun h => (Prod.mk.inj h).1,fun h => Prod.ext h (he x y hx hy h)⟩

lemma H_mono_on (μ : Law Ω) (f : Ω → Y) (g : Ω → X)
    (he : ∀ x y, 0 < μ.p x → 0 < μ.p y → g x = g y → f x = f y) : μ.H f ≤ μ.H g := by
  have h := H_pair_ge' μ g f
  rw [H_couple,CE_zero_on _ _ _ he,add_zero] at h
  exact h

lemma mixture (μ : Law Ω) (ν : Ω → Law Γ) (ρ : Law Γ)
    (he : ∀ f : Γ → ℝ, mean μ (fun x => mean (ν x) f) = mean ρ f) (g : Γ → X) :
    mean μ (fun x => (ν x).H g) ≤ ρ.H g := by
  rw [H_mean ρ,←he]
  refine mean_le _ fun x hx => kraft _ _ _ (prob_ge _ g) ?_ (prob_sum ρ g).le
  intro y hy
  refine prob_pos _ _ ?_
  have hh : ρ.p y = mean μ (fun x => (ν x).p y) := by
    have e := he (fun z => if z=y then 1 else 0)
    simpa [mean,mul_ite] using e.symm
  rw [hh]
  exact (mul_pos hx hy).trans_le (single_le_sum (s:=univ)
    (f:=fun z => μ.p z * (ν z).p y)
    (fun z _ => mul_nonneg (μ.nn z) ((ν z).nn y)) (mem_univ x))

end DiagonalDimension
