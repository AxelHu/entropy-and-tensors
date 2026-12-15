import DiagonalOverlap.Mean

/-! The lattice step: largest minimizer and reduction to terminal quotients. -/
noncomputable section
namespace DiagonalOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

variable {L G : Type*} [Lattice L] [BoundedOrder L]
  (c σ : L → ℝ) (s : ℝ)

/-- The functions in the application are the capacity and Haar-averaged
information. The hypotheses here are entirely order-theoretic. -/
structure Cuts : Prop where
  modular : ∀ U V, c U + c V = c (U ⊓ V) + c (U ⊔ V)
  submodular : ∀ U V, σ (U ⊓ V) + σ (U ⊔ V) ≤ σ U + σ V
  bounded : ∀ V, s ≤ c V + σ V
  base : c ⊥ + σ ⊥ = s

variable {c σ s}

theorem saturation_lattice (h : Cuts c σ s) {U V : L}
    (hu : c U + σ U = s) (hv : c V + σ V = s) :
    c (U ⊓ V) + σ (U ⊓ V) = s ∧ c (U ⊔ V) + σ (U ⊔ V) = s := by
  constructor <;> linarith only [h.modular U V, h.submodular U V, hu, hv,
    h.bounded (U ⊓ V), h.bounded (U ⊔ V)]

theorem largest_saturated (h : Cuts c σ s) (ρ : L → ℕ) (hr : StrictMono ρ) :
    ∃ V, c V + σ V = s ∧ ∀ U, c U + σ U = s → U ≤ V := by
  let P (m : ℕ) := ∃ V, c V + σ V = s ∧ ρ V = m
  have hp : P (ρ ⊥) := ⟨⊥, h.base, rfl⟩
  obtain ⟨V,hv,hd⟩ := Nat.findGreatest_spec (hr.monotone (le_top : (⊥ : L) ≤ ⊤)) hp
  refine ⟨V,hv,?_⟩
  intro U hu
  have hq : P (ρ (U ⊔ V)) := ⟨_, (saturation_lattice h hu hv).2, rfl⟩
  have he : ρ (U ⊔ V) ≤ ρ V := hd.symm ▸ Nat.le_findGreatest (hr.monotone le_top) hq
  have hw : V = U ⊔ V :=
    (le_sup_right : V ≤ U ⊔ V).eq_of_not_lt (fun e => he.not_gt (hr e))
  exact le_sup_left.trans hw.ge

/-- Every transformation preserving rank and the cut fixes the largest
minimizer. If a gap to the exact rate in an invariant saturated quotient
always forces a strictly larger minimizer, then the exact min-cut holds. -/
theorem exact_cut (h : Cuts c σ s) (ρ : L → ℕ) (hr : StrictMono ρ)
    (T : G → L → L) (hrT : ∀ g V, ρ (T g V) = ρ V)
    (hT : ∀ g V, c (T g V) + σ (T g V) = c V + σ V)
    (R : L → ℝ) (hrate : ∀ V, (∀ g, T g V = V) → σ V ≤ R V)
    (extend : ∀ V, (∀ g, T g V = V) → c V + σ V = s → σ V < R V →
       ∃ U, V < U ∧ c U + σ U = s) :
    IsLeast {r | ∃ V, (∀ g, T g V = V) ∧ r = c V + R V} s := by
  obtain ⟨V,hv,hmax⟩ := largest_saturated h ρ hr
  have fixed (g : G) : T g V = V :=
    (hmax _ ((hT g V).trans hv)).eq_of_not_lt (fun e => (hr e).ne (hrT g V))
  have eq : σ V = R V := by
    refine (hrate V fixed).eq_of_not_lt (fun e => ?_)
    obtain ⟨U,hU,he⟩ := extend V fixed hv e
    exact hU.not_ge (hmax U he)
  refine ⟨⟨V,fixed,by rw [← eq,hv]⟩, ?_⟩
  rintro _ ⟨U,hU,rfl⟩
  exact (h.bounded U).trans (by gcongr; exact hrate U hU)

end DiagonalOverlap
