import NilpotentSystems.Sections
import NilpotentSystems.Response
import PolynomialSpectrum.MassClosed

/-! Right-coset agreements of two embeddings already exhaust the whole spectrum. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

open PolynomialSpectrum BiasSpectrum
open scoped Ordinal

def metabelian (G : Type) [Group G] :=
  ⁅lowerCentralSeries G 1,lowerCentralSeries G 1⁆ = ⊥

def agreements (c : ℕ) : Set ℝ :=
  {r | ∃ (X G : Type) (_ : AddCommGroup X) (_ : Group G) (_ : Fintype X) (_ : Finite G)
    (K : Subgroup G) (φ ψ : Multiplicative X →* G) (g : G),
    lowerCentralSeries G c = ⊥ ∧ metabelian G ∧ Function.Injective φ ∧ Function.Injective ψ ∧
      chance K (fun x => φ x * (g * ψ x)⁻¹) = r}

theorem agreement_subset (c : ℕ) : agreements c ⊆ incidences c := by
  rintro _ ⟨X,G,_,_,_,_,K,φ,ψ,g,hc,_,_,_,rfl⟩
  exact ⟨Multiplicative X,G,inferInstance,inferInstance,inferInstance,inferInstance,K,_,hc,
    (Word.hom φ).mul (((Word.constant g).mul (Word.hom ψ)).inv),rfl⟩

theorem reverse (d : ℕ) : actualMass (d+1) ⊆ agreements (d+1) := by
  rintro _ ⟨X,A,P,hp,rfl⟩
  have h₀ := poly_const (X:=X.obj) (d+1) (0:A.obj)
  refine ⟨X.obj,Motion d X.obj A.obj,inferInstance,inferInstance,inferInstance,inferInstance,
    Motion.gauge _ _ _,Motion.track hp,Motion.track h₀,Motion.adjust d X.obj (-P 0),
    Motion.nilpotent _ _ _,Motion.metabelian _ _ _,Motion.track_inj _,Motion.track_inj _,?_⟩
  unfold mass chance
  apply Fintype.expect_equiv Multiplicative.toAdd
  intro x
  simp only [Motion.detects hp x]

theorem agreement_spectrum (d : ℕ) :
    agreements (d+1) = incidences (d+1) ∧ incidences (d+1) = actualMass (d+1) :=
  ⟨Subset.antisymm (agreement_subset _) ((forward _).trans (reverse _)),
   Subset.antisymm (forward _) ((reverse _).trans (agreement_subset _))⟩

theorem incidence_spectrum (d : ℕ) :
    IsClosed (incidences (d+1)) ∧ (∀ r ∈ incidences (d+1), ∃ q : ℚ, (q:ℝ) = r) ∧
    stage (incidences (d+1)) (ω^(d:Rank)) = {0} := by
  rw [(agreement_spectrum d).2]
  exact system_spectrum d

#print axioms agreement_spectrum
#print axioms incidence_spectrum

end NilpotentSystems
