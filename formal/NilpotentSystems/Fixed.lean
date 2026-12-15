import NilpotentSystems.Conjugates
import NilpotentSystems.Orbits

/-! Fixed-point ratios in transitive actions, filtered by nilpotency class and the element's depth. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

open PolynomialSpectrum

def fixed (n b : ℕ) : Set ℝ :=
  {r | ∃ (G Y : Type) (_ : Group G) (_ : Fintype G) (_ : Fintype Y) (_ : Nonempty Y)
    (_ : MulAction G Y) (_ : MulAction.IsPretransitive G Y) (a : G),
      lowerCentralSeries G b = ⊥ ∧ a ∈ layer G n ∧ ratio Y a = r}

variable {n c : ℕ}

theorem fixed_upper (n c : ℕ) : fixed n (n+c) ⊆ actualMass c := by
  rintro _ ⟨G,Y,_,_,_,t,_,_,a,hc,ha,rfl⟩
  rw [ratio_orbit (Classical.choice t)]
  exact conjugate_mass hc ha _

def teeth {G : Type} [Group G] : ℕ → G → Prop
  | 0, _ => True
  | n+1, a => ∃ x b : G, teeth n b ∧ ⁅x,b⁆ = a

lemma teeth_layer {G : Type} [Group G] {a : G} (h : teeth n a) :
    a ∈ layer G (n+1) := by
  induction n generalizing a with
  | zero => exact mem_top _
  | succ n ih =>
    obtain ⟨x,b,hb,rfl⟩ := h
    rw [Nat.add_comm (n+1) 1]
    exact layer_bracket G 1 (n+1) (commutator_mem_commutator (mem_top _) (ih hb))

def restricted (n b : ℕ) : Set ℝ :=
  {r | ∃ (G Y : Type) (_ : Group G) (_ : Fintype G) (_ : Fintype Y) (_ : Nonempty Y)
    (_ : MulAction G Y) (_ : MulAction.IsPretransitive G Y) (_ : FaithfulSMul G Y) (a : G),
      metabelian G ∧ lowerCentralSeries G b = ⊥ ∧ teeth n a ∧ ratio Y a = r}

theorem restricted_subset (n b : ℕ) : restricted n b ⊆ fixed (n+1) b := by
  rintro _ ⟨G,Y,_,_,_,_,_,_,_,a,_,hc,ha,rfl⟩
  exact ⟨G,Y,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,a,hc,teeth_layer ha,rfl⟩

end NilpotentSystems
