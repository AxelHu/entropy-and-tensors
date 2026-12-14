import ArityCost.Cost
import ArityCost.Symmetry

/-! With k=4n slots and B=4b input digits, each slot must pay
at least n²b=k²B/64 digits on average. -/
namespace ArityCost
open Finset Function LocalDecoder
noncomputable section
variable {p a b t L m n M : ℕ}

namespace Scale
variable (h : Scale n m b) [NeZero p]

theorem quadratic (a : 2 ≤ n) (w : (4*n)^n ≤ b) (hp : p.Prime) :
    let g := doubled a w
    Surjective (g.see p) ∧
    Nat.card (g.space p ⧸ g.box p) = p^(4*b) ∧
    (∀ e : Slots (2*n) ≃ Slots (2*n), ∀ x, g.joint p (x ∘ e) = g.joint p x) ∧
    (∀ x : Slots (2*n) → g.space p, (∀ s, x s ∈ g.box p) → g.joint p x = 0) ∧
    ∀ K : g.labels p, g.joint p ∈ LayerCriterion.Slices
      (Cyc p (2*(2*n*b))) (fun s => (K s).mkQ) →
      (p^(n^2*b))^(4*n) ≤ ∏ s, Nat.card (g.space p ⧸ K s) := by
  let g := doubled a w
  refine ⟨g.onto,g.index,g.symmetric,g.vanish,fun K z => ?_⟩
  rw [←pow_mul,show n^2*b*(4*n)=2*n*b*(2*n*n) by ring]
  exact g.cost hp K z

end Scale

end
end ArityCost
