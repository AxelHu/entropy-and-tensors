import ArityCost.Witness
import LayerCriterion.Layers

/-! The scalar obstruction: the average cost per slot has to grow
quadratically in the number of slots, relative to the original observation. -/
namespace ArityCost
open Finset Function LocalDecoder
noncomputable section
variable {p a b t L m n M : ℕ}

namespace Scale
variable (h : Scale n m b) [NeZero p]

lemma cost (hp : p.Prime) (K : h.labels p)
    (good : h.joint p ∈ LayerCriterion.Slices (Cyc p (2*(m*b))) (fun s => (K s).mkQ)) :
    p^(m*b*(m*n)) ≤ ∏ s, Nat.card (h.space p ⧸ K s) := by
  by_contra! e
  obtain ⟨t,x,k,z⟩ := hit hp (show h.cheap K from e)
  apply z
  have g := LayerCriterion.layer_of_slices good (↑(p^t : ℕ) : ℤ) x
  simp only [natCast_zsmul] at g
  exact g fun s => by rw [←map_nsmul]; exact (Submodule.Quotient.mk_eq_zero _).mpr (k s)

theorem lower_bound (hp : p.Prime) :
    Surjective (h.see p) ∧
    Nat.card (h.space p ⧸ h.box p) = p^(4*b) ∧
    (∀ x : Slots m → h.space p, (∀ s, x s ∈ h.box p) → h.joint p x = 0) ∧
    ∀ K : h.labels p,
      h.joint p ∈ LayerCriterion.Slices (Cyc p (2*(m*b))) (fun s => (K s).mkQ) →
        p^(m*b*(m*n)) ≤ ∏ s, Nat.card (h.space p ⧸ K s) :=
  ⟨h.onto,h.index,h.vanish,h.cost hp⟩

lemma doubled (a : 2 ≤ n) (w : (4*n)^n ≤ b) : Scale n (2*n) b :=
  ⟨by omega, le_rfl, by omega, by simpa [←mul_assoc] using w⟩

end Scale

end
end ArityCost
