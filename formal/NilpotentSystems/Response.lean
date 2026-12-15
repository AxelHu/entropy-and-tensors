import NilpotentSystems.Expressions
import NilpotentSystems.Sampling
import NilpotentSystems.Incidence
import PolynomialSpectrum.MassUpper

/-! Exact degree-preserving reduction of word incidence in nilpotent targets. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

open PolynomialSpectrum

variable {X G Y : Type} [Group X] [Group G] [Group Y] [Fintype X] [Finite G]
  {c : ℕ} {f : X → G}

def chance (K : Subgroup G) (f : X → G) := 𝔼 x, if f x ∈ K then (1:ℝ) else 0

omit [Finite G] in
lemma via_grid {u : ℕ} (hx : lowerCentralSeries X u = ⊥) (K : Subgroup G)
    (hh : ∀ {J : Type} [Fintype J] {Q : Input J → X}, Expr (fun _ => 1) 0 Q →
      Cut c {z | f (Q z) ∈ K}) :
    chance K f ∈ actualMass c := by
  obtain ⟨J,t,Q,hQ,hU⟩ := grid_uniform X hx
  obtain ⟨b,hb,hb'⟩ := hh hQ
  let M := b*Nat.card X
  haveI : NeZero M := ⟨(Nat.mul_pos hb Nat.card_pos).ne'⟩
  obtain ⟨A,P,hP,h⟩ := hb' M (Nat.dvd_mul_right _ _)
  refine ⟨{obj:=NilpotentSystems.Grid M J},A,P,hP,?_⟩
  rw [chance,← hU M (Nat.dvd_mul_left _ _),mass]
  apply Finset.expect_congr rfl
  intro z _
  have h' := h (reps z)
  rw [show digits M (reps z) = z by ext i; exact ZMod.natCast_zmod_val _] at h'
  simp only [mem_setOf_eq] at h'
  simp only [h']

lemma Word.small_source (hf : Word f) (hc : lowerCentralSeries G c = ⊥)
    (hx : lowerCentralSeries X c = ⊥) (K : Subgroup G) :
    chance K f ∈ actualMass c :=
  via_grid hx K (fun hQ => incidence hc K (hf.expr hQ))

lemma Haar.surjection [Fintype Y] {π : X →* Y} (h : Function.Surjective π) :
    Haar ⊤ π := by
  refine ⟨fun _ => mem_top _,?_⟩
  intro y _ r
  obtain ⟨x,rfl⟩ := h y
  exact Fintype.expect_equiv (Equiv.mulLeft x) _ _ (fun z => congrArg r (map_mul π x z).symm)

theorem Word.to_system (hf : Word f) (hc : lowerCentralSeries G c = ⊥) (K : Subgroup G) :
    chance K f ∈ actualMass c := by
  let H := lowerCentralSeries X c
  let π := QuotientGroup.mk' H
  letI : Fintype (X ⧸ H) := Fintype.ofFinite _
  obtain ⟨g,hg,he⟩ := hf.reduce hc
  have h := hg.small_source hc (WordSpectrum.series_quotient H le_rfl) K
  have hh : Haar ⊤ π := Haar.surjection (QuotientGroup.mk'_surjective _)
  have hk := hh.uniform (fun y => if g y ∈ K then (1:ℝ) else 0)
  have h' : chance K f = chance K g := by
    unfold chance
    rw [←hk]
    apply Finset.expect_congr rfl
    intro x _
    rw [show g (π x) = _ from he x]
  rwa [h']

def incidences (c : ℕ) : Set ℝ :=
  {r | ∃ (X G : Type) (_ : Group X) (_ : Group G) (_ : Fintype X) (_ : Finite G)
    (K : Subgroup G) (f : X → G), lowerCentralSeries G c = ⊥ ∧ Word f ∧ chance K f = r}

theorem forward (c : ℕ) : incidences c ⊆ actualMass c := by
  rintro _ ⟨X,G,_,_,_,_,K,f,hc,hf,rfl⟩
  exact hf.to_system hc K

#print axioms forward

end NilpotentSystems
