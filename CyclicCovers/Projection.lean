import CyclicCovers.Action
import CyclicCovers.Costs
import Mathlib.Algebra.Group.TypeTags.Finite

/-! Any ordinary cover upstairs projects, at exactly the same cost, to an
integer cover of demand N downstairs; equality for an optimal starting
cover. The action on each fibre is regular. -/
namespace CyclicCovers
open Finset

variable {I V : Type*} {N : ℕ}

def rotation (I V : Type*) (N : ℕ) (_ : I) (g : Multiplicative (ZMod N)) :
    Equiv.Perm (V × ZMod N) := Equiv.prodCongr (Equiv.refl V) (Equiv.addRight g.toAdd)

lemma rotate_action (I V : Type*) (N : ℕ) : Action (rotation I V N) := by
  intro _ g h v
  change (v.1, v.2 + (g.toAdd + h.toAdd)) = (v.1,v.2+h.toAdd+g.toAdd)
  rw [add_comm g.toAdd,add_assoc]

lemma rotate_stable {Γ : (I → V × ZMod N) → Prop} (hc : Closed Γ) :
    Stable (rotation I V N) Γ := fun e he g => hc e g.toAdd he

lemma rotate_fixed {C : I → Finset (V × ZMod N)} (hc : Fixed (rotation I V N) C) :
    Invariant C := fun i v t a h => hc i (Multiplicative.ofAdd a) (v,t) h

variable [NeZero N] [Fintype I] [Fintype V] {H : (I → V) → Prop}
  {w : I → V → ℕ} {C : I → Finset (V × ZMod N)}

lemma rotation_card (N : ℕ) [NeZero N] : Fintype.card (Multiplicative (ZMod N)) = N :=
  (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card N)

noncomputable def fibres (C : I → Finset (V × ZMod N)) (i : I) (v : V) := by
  classical
  exact ∑ t : ZMod N, if (v,t) ∈ C i then (1:ℕ) else 0

lemma fibres_cost (C : I → Finset (V × ZMod N)) :
    ∑ i, ∑ v, fibres C i v = cost C := by
  classical
  apply sum_congr rfl
  intro i _
  rw [show (C i).card = ∑ p : V × ZMod N, (if p ∈ C i then 1 else 0 : ℕ) by simp,
      Fintype.sum_prod_type]
  rfl

omit [Fintype V] [Fintype I] in
lemma fibre_eq (C : I → Finset (V × ZMod N)) (i : I) (v : V) (t : ZMod N) :
    tally (rotation I V N) C i (v,t) = fibres C i v := by
  classical
  let f := fun s => if (v,s) ∈ C i then (1:ℕ) else 0
  unfold tally fibres
  apply Eq.trans _ (Equiv.sum_comp (Multiplicative.toAdd.trans (Equiv.addLeft t)) f)
  apply sum_congr rfl
  intro g _
  unfold f
  by_cases h : (v,t+g.toAdd) ∈ C i
  · exact (if_pos h).trans (if_pos h).symm
  · exact (if_neg h).trans (if_neg h).symm

omit [Fintype V] in
theorem project_demand (hw : ∀ e, H e → N ≤ ∑ i, w i (e i))
    (hc : Hits (lift N H w) C) (e : I → V) (he : H e) :
    N ≤ ∑ i, fibres C i (e i) := by
  obtain ⟨b,hb⟩ := projects hw he
  have h := tally_hits (rotate_stable (closed N H w)) hc _ hb
  simpa only [rotation_card,fibre_eq] using h

theorem optimal_lift (hw : ∀ e, H e → N ≤ ∑ i, w i (e i))
    (hp : ∀ i v, w i v ≤ N)
    (hmin : ∀ t : I → V → ℕ, (∀ e, H e → N ≤ ∑ i, t i (e i)) →
      ∑ i, ∑ v, w i v ≤ ∑ i, ∑ v, t i v) (hc : Hits (lift N H w) C) :
    cost (segments N w) ≤ cost C := by
  rw [cost_segments hp,← fibres_cost C]
  exact hmin _ (project_demand hw hc)

end CyclicCovers
