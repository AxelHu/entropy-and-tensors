import ChannelFlags.Distance

/-! Output-rank distance from a uniformly cheap system. -/
open Finset
namespace ChannelFlags
set_option maxHeartbeats 1200000

open Module

theorem perturb {K U V W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (B T : U →ₗ[K] V →ₗ[K] W) {X A : Submodule K U} {Y C : Submodule K V}
    [FiniteDimensional K A] [FiniteDimensional K C] (hx : X ≤ A) (hy : Y ≤ C) :
    cost B X Y ≤ cost T X Y + cost (B-T) A C := by
  haveI := Submodule.finiteDimensional_of_le hx
  haveI := Submodule.finiteDimensional_of_le hy
  haveI := map₂_finite T X Y
  haveI := map₂_finite (B-T) A C
  have sub : Submodule.map₂ B X Y ≤ Submodule.map₂ T X Y ⊔ Submodule.map₂ (B-T) A C := by
    apply Submodule.map₂_le.mpr
    intro x ex y ey
    exact Submodule.mem_sup.mpr ⟨T x y,Submodule.apply_mem_map₂ T ex ey,(B-T) x y,
      Submodule.apply_mem_map₂ (B-T) (hx ex) (hy ey),by simp⟩
  have e := Submodule.finrank_mono sub
  have := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.map₂ T X Y) (Submodule.map₂ (B-T) A C)
  unfold cost
  omega

theorem rigidity {K U V W I : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (B : U →ₗ[K] V →ₗ[K] W) (D : I → Type*)
    [∀ i, DivisionRing (D i)] [∀ i, Algebra K (D i)]
    (u : ∀ i, U →ₗ[K] D i) (v : ∀ i, V →ₗ[K] D i) (p : ∀ i, W →ₗ[K] D i)
    (view : ∀ i x y, p i (B x y) = u i x * v i y)
    (sep : ∀ x y, x ≠ 0 → y ≠ 0 → ∃ i, u i x ≠ 0 ∧ v i y ≠ 0)
    (X : ℕ → Submodule K U) (Y : ℕ → Submodule K V)
    (mx : Monotone X) (my : Monotone Y) (n : ℕ) (hn : 0 < n)
    (sx : ∀ k ≤ n, finrank K (X k) = k)
    (sy : ∀ k ≤ n, finrank K (Y k) = k)
    (T : U →ₗ[K] V →ₗ[K] W) (r t : ℝ) (hr : 0 ≤ r) (ht : r ≤ 2)
    (bound : ∀ k : ℕ, 1 ≤ k → k ≤ n → (cost T (X k) (Y k) : ℝ) ≤ r*k+t) :
    (1-r/2)*n-r-t ≤ (cost (B-T) (X n) (Y n) : ℝ) := by
  haveI := Module.finite_of_finrank_pos (show 0 < finrank K (X n) by rwa [sx n le_rfl])
  haveI := Module.finite_of_finrank_pos (show 0 < finrank K (Y n) by rwa [sy n le_rfl])
  rw [sub_le_iff_le_add',add_comm]
  apply finite_bound B D u v p view sep X Y mx my n hn sx sy r _ hr ht
  intro k lo hi
  have e : (cost B (X k) (Y k):ℝ) ≤
      (cost T (X k) (Y k):ℝ) + (cost (B-T) (X n) (Y n) : ℝ) := by
    exact_mod_cast perturb B T (mx hi) (my hi)
  linarith [bound k lo hi]
end ChannelFlags
