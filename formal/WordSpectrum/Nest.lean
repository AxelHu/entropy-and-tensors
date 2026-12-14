import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Abelianization.Defs
import BiasSpectrum.Base

/-! Right-nested commutators, with zero-based indexing for the lower central series. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

open scoped commutatorElement
variable {G H : Type} [Group G] [Group H] {n : ℕ}

def nest : (n : ℕ) → (Fin (n+1) → G) → G
  | 0, x => x 0
  | n+1, x => ⁅x 0,nest n (fun i => x i.succ)⁆

lemma nest_mem (n : ℕ) (x : Fin (n+1) → G) :
    nest n x ∈ lowerCentralSeries G n := by
  induction n with
  | zero => exact Subgroup.mem_top _
  | succ n ih =>
    rw [nest]
    change _ ∈ ⁅lowerCentralSeries G n,⊤⁆
    rw [Subgroup.commutator_comm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (ih _)

lemma nest_map (φ : G →* H) (n : ℕ) (x : Fin (n+1) → G) :
    φ (nest n x) = nest n (φ ∘ x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nest,nest,map_commutatorElement,ih];rfl

lemma central_last (h : lowerCentralSeries G (n+1) = ⊥)
    {a : G} (ha : a ∈ lowerCentralSeries G n) (b : G) : Commute a b :=
  commutatorElement_eq_one_iff_mul_comm.mp (by
    apply Subgroup.mem_bot.mp
    rw [← h]
    exact Subgroup.commutator_mem_commutator ha (Subgroup.mem_top b))

end WordSpectrum
