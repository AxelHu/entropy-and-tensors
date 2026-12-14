import WordSpectrum.Nest
import Mathlib.Tactic.Group

/-! The final layer is central; passing one layer down preserves all inner variables. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

open scoped commutatorElement
variable {G H : Type} [Group G] [Group H] {n : ℕ}

lemma series_surjection {φ : G →* H} (hφ : Function.Surjective φ) (n : ℕ) :
    (lowerCentralSeries G n).map φ = lowerCentralSeries H n := by
  induction n with
  | zero => exact Subgroup.map_top_of_surjective φ hφ
  | succ n ih =>
    change Subgroup.map φ ⁅lowerCentralSeries G n,⊤⁆ = ⁅lowerCentralSeries H n,⊤⁆
    rw [Subgroup.map_commutator,ih,Subgroup.map_top_of_surjective φ hφ]

lemma series_quotient (N : Subgroup G) [N.Normal] (hn : lowerCentralSeries G n ≤ N) :
    lowerCentralSeries (G ⧸ N) n = ⊥ := by
  rw [← series_surjection (QuotientGroup.mk'_surjective N),Subgroup.map_eq_bot_iff,
    QuotientGroup.ker_mk']
  exact hn

lemma last_swap (h : lowerCentralSeries G (n+2) = ⊥)
    (a : G) {u : G} (hu : u ∈ lowerCentralSeries G n) (b : G) :
    Commute ⁅a,u⁆ b := by
  apply central_last h
  rw [← commutatorElement_inv]
  exact (lowerCentralSeries G (n+1)).inv_mem
    (Subgroup.commutator_mem_commutator hu (Subgroup.mem_top _))

lemma expand_left (a b c : G) :
    ⁅a*b,c⁆ = a*⁅b,c⁆*a⁻¹*⁅a,c⁆ := by simp only [commutatorElement_def];group

lemma expand_right (a b c : G) :
    ⁅a,b*c⁆ = ⁅a,b⁆*(b*⁅a,c⁆*b⁻¹) := by simp only [commutatorElement_def];group

lemma product_left (h : lowerCentralSeries G (n+2) = ⊥) (a b : G)
    {u : G} (hu : u ∈ lowerCentralSeries G n) : ⁅a*b,u⁆ = ⁅a,u⁆*⁅b,u⁆ := by
  rw [expand_left,←(last_swap h b hu a).eq,mul_inv_cancel_right,(last_swap h b hu _).eq]

lemma product_right (h : lowerCentralSeries G (n+2) = ⊥)
    (a b : G) {u : G} (hu : u ∈ lowerCentralSeries G n) :
    ⁅a,b*u⁆ = ⁅a,b⁆*⁅a,u⁆ := by
  rw [expand_right,←(last_swap h a hu b).eq,mul_inv_cancel_right]

lemma quotient_replace (h : lowerCentralSeries G (n+1) = ⊥)
    (a : G) {u v : G} (he : QuotientGroup.mk' (lowerCentralSeries G n) u =
      QuotientGroup.mk' (lowerCentralSeries G n) v) : ⁅a,u⁆ = ⁅a,v⁆ := by
  have d : u⁻¹*v ∈ lowerCentralSeries G n := QuotientGroup.eq.mp he
  have hc := (central_last h d a).symm.commutator_eq
  have e := expand_right a u (u⁻¹*v)
  rw [hc,mul_one,mul_inv_cancel,mul_one,mul_inv_cancel_left] at e
  exact e.symm

end WordSpectrum
