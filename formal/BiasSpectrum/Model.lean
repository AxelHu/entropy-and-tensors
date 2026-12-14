import BiasSpectrum.Laws
import BiasSpectrum.Weights
import BiasSpectrum.Descent
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Partition models of bounded exponent. The external algebraic input
is isolated from the local topological descent. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped BigOperators Classical
open scoped Ordinal

variable {κ A : Type} [DecidableEq κ] [Fintype κ] [AddCommGroup A]
  {N : ℕ} [NeZero N]


structure Space (N : ℕ) where
  obj : Type
  [group : AddCommGroup obj]
  [finite : Fintype obj]
  ann : ∀ x : obj, N • x = 0

attribute [instance] Space.group Space.finite

abbrev Source (N : ℕ) (n : κ → ℕ) (i : κ) := Fin (n i) → ZMod N

structure Model (κ A : Type) [DecidableEq κ] [AddCommGroup A] (N : ℕ) where
  H : Slot κ → Space N
  P : (∀ s, (H s).obj) → A
  linear : Form P

namespace Model
variable (M : Model κ A N)

abbrev Atoms (n : κ → ℕ) := ∀ s, (∀ i, Source N n i) → (M.H s).obj

def tested {n : κ → ℕ} (F : M.Atoms n) : Prop :=
  Realizes F ∧ ∀ s : Slot κ, s.val.card = 1 → ∀ ψ : AddChar (M.H s).obj ℂ,
    ψ ≠ 0 → bias ψ (F s) = 0

def output {n : κ → ℕ} (F : M.Atoms n) : Law A :=
  law (fun x => M.P (assemble F x))

def actual : Set (Law A) := {ν | ∃ (n : κ → ℕ) (F : M.Atoms n), M.tested F ∧ M.output F = ν}

def center : Law A := law M.P

def cost (s : Slot κ) := primeLength (Fintype.card (M.H s).obj)

def weight : Rank := tally (counts (fun s : Slot κ => s.val.card) M.cost) (Fintype.card κ - 1)

/-- The full slot is translated by an injective homomorphism.
Empty input index sets have no full slot. -/
def Faithful : Prop :=
  ∀ s : Slot κ, s.val = Finset.univ → ∃ g : (M.H s).obj →+ A, Function.Injective g ∧
    ∀ (x : ∀ t, (M.H t).obj) z, M.P (x + Pi.single s z) = M.P x + g z

def Smaller (L : Model κ A N) : Prop :=
  L.weight < M.weight ∧ (M.Faithful → L.Faithful)

/-- The local finite-list assertion to be supplied by the algebraic reduction. -/
def Step : Prop :=
  ∀ (s : Slot κ), 2 ≤ s.val.card → ∀ ψ : AddChar (M.H s).obj ℂ, ψ ≠ 0 →
    ∀ ε : ℝ, 0 < ε → ∃ S : Finset (Model κ A N),
      (∀ L ∈ S, M.Smaller L) ∧
      ∀ (n : κ → ℕ) (F : M.Atoms n), M.tested F → ε ≤ bias ψ (F s) →
        ∃ L ∈ S, M.output F ∈ L.actual

lemma center_below : ∀ ν ∈ closure M.actual, below M.center ν := by
  apply closure_minimal _ (closed_above M.center)
  rintro _ ⟨n,F,hF,rfl⟩ χ
  exact replace_all M.linear hF.1 χ

lemma compact [Fintype A] : IsCompact (closure M.actual) := by
  apply (isCompact_closedBall (0 : Law A) 1).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  rintro _ ⟨n,F,_,rfl⟩
  rw [Metric.mem_closedBall,dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 1)]
  intro χ
  rw [Pi.zero_apply,dist_zero_right]
  exact law_le _ χ

private abbrev TestIndex := {p : (s : Slot κ) × AddChar (M.H s).obj ℂ //
    2 ≤ p.1.val.card ∧ p.2 ≠ 0}

lemma refinement (hs : M.Step) (ν : Law A) (hne : ν ≠ M.center) :
    ∃ (S : Finset (Model κ A N)) (O : Set (Law A)), IsOpen O ∧ ν ∈ O ∧
      O ∩ M.actual ⊆ ⋃ L ∈ S, closure L.actual ∧ ∀ L ∈ S, M.Smaller L := by
  obtain ⟨U,V,hu,hv,hm,hν,hdis⟩ := t2_separation hne.symm
  obtain ⟨ε,hε,haway⟩ := away_from_center M.P (hu.mem_nhds hm)
  have claim : ∀ z : M.TestIndex, ∃ S : Finset (Model κ A N),
      (∀ L ∈ S, M.Smaller L) ∧
      ∀ (n : κ → ℕ) (F : M.Atoms n), M.tested F → ε ≤ bias z.val.2 (F z.val.1) →
        ∃ L ∈ S, M.output F ∈ L.actual :=
    fun z => hs z.val.1 z.property.1 z.val.2 z.property.2 ε hε
  choose T ht he using claim
  refine ⟨Finset.univ.biUnion T,V,hv,hν,?_,?_⟩
  · rintro ν' ⟨hv',n,F,hF,rfl⟩
    obtain ⟨s,ψ,hψ,hbias⟩ := haway hF.1 (fun hx => Set.disjoint_left.mp hdis hx hv')
    have hs' : 2 ≤ s.val.card := by
      have h₁ := Finset.card_pos.mpr s.property
      by_contra! h
      rw [hF.2 s (by omega) ψ hψ] at hbias
      exact hε.not_ge hbias
    let z : M.TestIndex := ⟨⟨s,ψ⟩,hs',hψ⟩
    obtain ⟨L,hL,hν'⟩ := he z n F hF hbias
    exact mem_iUnion₂.mpr ⟨L,Finset.mem_biUnion.mpr ⟨z,Finset.mem_univ _,hL⟩,subset_closure hν'⟩
  · intro L hL
    obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp hL
    exact ht z L hz

def atlas (h : ∀ L : Model κ A N, L.Step) : Atlas (Model κ A N) (Law A) where
  actual := actual
  weight := weight
  center := center
  refine := by
    intro L ν _ hn
    obtain ⟨S,O,ho,hm,hc,hs⟩ := L.refinement (h L) ν hn
    exact ⟨S,O,ho,hm,hc,fun M hm => (hs M hm).1⟩

theorem limit_laws (h : ∀ L : Model κ A N, L.Step) :
    (∀ ν ∈ closure M.actual, ν ∈ range (center (κ:=κ) (A:=A) (N:=N)) ∧
      MinimumAt below (closure M.actual) ν) ∧
    stage (closure M.actual) M.weight ⊆ {M.center} :=
  (atlas h).descent below center_below M

#print axioms limit_laws
end Model

end
end BiasSpectrum
