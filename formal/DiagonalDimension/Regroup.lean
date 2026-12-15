import DiagonalDimension.ScaleGain

/-! Permuting and regrouping independent finite samples. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {I Ω Γ K : Type*} [Fintype I] [Fintype Ω] [Fintype Γ]

variable {Δ : Type*} [Fintype Δ] (μ : Law Ω) (ν : Law Γ) (ρ : Law Δ)

lemma maps_assoc :
    maps (indep μ (indep ν ρ)) (indep (indep μ ν) ρ)
      (fun p => ((p.1,p.2.1),p.2.2)) := by
  refine maps_equiv _ _ (Equiv.prodAssoc _ _ _).symm ?_
  intro x
  exact (mul_assoc _ _ _).symm

lemma maps_132 :
    maps (indep (indep μ ρ) ν) (indep (indep μ ν) ρ)
      (fun p => ((p.1.1,p.2),p.1.2)) := by
  let e : (Ω × Δ) × Γ ≃ (Ω × Γ) × Δ :=
    ⟨fun p => ((p.1.1,p.2),p.1.2),fun p => ((p.1.1,p.2),p.1.2),fun _ => rfl,fun _ => rfl⟩
  refine maps_equiv _ _ e ?_
  intro p
  exact mul_right_comm _ _ _

omit [Fintype I] in
lemma maps.signal_eq {μ : Law Ω} {ν : Law Γ} {u : Ω → Γ} (hu : maps μ ν u) (s X : Γ → I → ℝ) :
    signal μ (fun x => s (u x)) (fun x => X (u x)) = signal ν s X :=
  hu.ce s (fun x => grid (s x) (X x))

end DiagonalDimension
