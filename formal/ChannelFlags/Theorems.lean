import ProductFlags
import ChannelFlags.Distribution

/-! Direct interface for a family of multiplication views. -/
open Finset
namespace ChannelFlags
set_option maxHeartbeats 1200000

open Module
variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
variable {I : Type*}

open ProductFlags Real
variable (B : U →ₗ[K] V →ₗ[K] W) (D : I → Type*)
  [∀ i, DivisionRing (D i)] [∀ i, Algebra K (D i)]
  (u : ∀ i, U →ₗ[K] D i) (v : ∀ i, V →ₗ[K] D i) (p : ∀ i, W →ₗ[K] D i)
  (view : ∀ i x y, p i (B x y) = u i x * v i y)
  (sep : ∀ x y, x ≠ 0 → y ≠ 0 → ∃ i, u i x ≠ 0 ∧ v i y ≠ 0)

include view sep in
theorem interval
    (X : ℕ → Submodule K U) (Y : ℕ → Submodule K V)
    (mx : Monotone X) (my : Monotone Y) (sx : ∀ n, finrank K (X n) = n)
    (sy : ∀ n, finrank K (Y n) = n) {a b : ℕ} (ab : a ≤ b)
    (cheap : ∀ k : ℕ, a < k → k ≤ b → cost B (X k) (Y k) + 2 < 2*k) :
    b ≤ cost B (X a) (Y a) := by
  by_cases e : 0 < b
  · exact interval_bound (D := D) ⟨u,v,p,view,sep⟩ X Y mx my sx sy ab e cheap
  · omega

include view sep in
theorem optimal
    (X : ℕ → Submodule K U) (Y : ℕ → Submodule K V)
    (mx : Monotone X) (my : Monotone Y) (sx : ∀ n, finrank K (X n) = n)
    (sy : ∀ n, finrank K (Y n) = n) :
    let d := fun n => cost B (X (n+1)) (Y (n+1))
    (∀ N, ∃ n ≥ N, 2*n ≤ d n) ∧
    ∀ N : ℕ, 1 ≤ N → minimal N ≤ integrated d N ∧
      ∀ r : ℝ, 1 ≤ r → r ≤ 2 → total (test r) d N ≤ optimum (test r) (log r) N := by
  have C : Atlas B D := ⟨u,v,p,view,sep⟩
  have h := regular C X Y mx my sx sy
  exact ⟨h.late, fun _ hn => h.optimal hn⟩
end ChannelFlags
