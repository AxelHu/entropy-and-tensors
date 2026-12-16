import ChannelFlags.Skinny

/-! Slice-rank robustness in its equivalent subspace formulation. -/
open Finset
namespace ChannelFlags
set_option maxHeartbeats 1200000

open Module
theorem slice_distance {K U V W I : Type*} [Field K]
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
    (T : U →ₗ[K] V →ₗ[K] W) (P : Submodule K U) (Q : Submodule K V)
    (r t : ℝ) (hr : 0 ≤ r) (hl : r ≤ 2) (ht : 0 ≤ t)
    (bound : ∀ k : ℕ, 1 ≤ k → k ≤ n → (cost T (X k) (Y k) : ℝ) ≤ r*k+t) :
    (1-r/2)*n-r-t ≤
      ((n:ℝ)-finrank K ↥(X n ⊓ P)) + ((n:ℝ)-finrank K ↥(Y n ⊓ Q)) +
      (cost (B-T) (X n ⊓ P) (Y n ⊓ Q) : ℝ) := by
  haveI := Module.finite_of_finrank_pos (show 0 < finrank K (X n) by rwa [sx n le_rfl])
  haveI := Module.finite_of_finrank_pos (show 0 < finrank K (Y n) by rwa [sy n le_rfl])
  haveI := Submodule.finiteDimensional_of_le (show X n ⊓ P ≤ X n from inf_le_left)
  haveI := Submodule.finiteDimensional_of_le (show Y n ⊓ Q ≤ Y n from inf_le_left)
  let F := (through X mx n hn sx).cut P.mkQ
  let G := (through Y my n hn sy).cut Q.mkQ
  have fx (k : ℕ) (h : k ≤ n) : F.atN k = X k ⊓ P := by
    change X (min k n) ⊓ LinearMap.ker P.mkQ = _
    rw [Submodule.ker_mkQ,min_eq_left h]
  have gy (k : ℕ) (h : k ≤ n) : G.atN k = Y k ⊓ Q := by
    change Y (min k n) ⊓ LinearMap.ker Q.mkQ = _
    rw [Submodule.ker_mkQ,min_eq_left h]
  have fbound (k : ℕ) (h : k ≤ n) : F.w k ≤ k := by
    unfold Flag.w
    rw [fx k h]
    haveI := Submodule.finiteDimensional_of_le (mx h)
    exact (Submodule.finrank_mono (show X k ⊓ P ≤ X k from inf_le_left)).trans_eq (sx _ h)
  have gbound (k : ℕ) (h : k ≤ n) : G.w k ≤ k := by
    unfold Flag.w
    rw [gy k h]
    haveI := Submodule.finiteDimensional_of_le (my h)
    exact (Submodule.finrank_mono (show Y k ⊓ Q ≤ Y k from inf_le_left)).trans_eq (sy _ h)
  suffices h : (1-r/2)*n-r-t ≤
      ((n:ℝ)-F.w n) + ((n:ℝ)-G.w n) +
      (cost (B-T) (X n ⊓ P) (Y n ⊓ Q) : ℝ) by
    unfold Flag.w at h
    rwa [fx _ le_rfl,gy _ le_rfl] at h
  by_cases e : 0 < F.w n
  · have C : Atlas B D := ⟨u,v,p,view,sep⟩
    obtain ⟨k,lo,hi,h₁,h₂⟩ := skinny C F G (fbound 1 hn) (gbound 1 hn) n hn e
    have hx : (F.w n:ℝ) ≤ n := by exact_mod_cast fbound _ le_rfl
    have hd : (G.w n:ℝ) ≤ cost B (F.atN k) (G.atN k) := by exact_mod_cast h₁
    have hk : 2*(k:ℝ)+F.w n+G.w n ≤ (cost B (F.atN k) (G.atN k) : ℝ) + 2 + 2*n :=
      by exact_mod_cast h₂
    have hb : (cost B (F.atN k) (G.atN k):ℝ) ≤
        r*k + (t+cost (B-T) (X n ⊓ P) (Y n ⊓ Q)) := by
      have hX : F.atN k ≤ X n ⊓ P := by rw [← fx _ le_rfl]; exact F.mono hi
      have hY : G.atN k ≤ Y n ⊓ Q := by rw [← gy _ le_rfl]; exact G.mono hi
      haveI := Submodule.finiteDimensional_of_le (mx hi)
      haveI := Submodule.finiteDimensional_of_le (my hi)
      have hC := (perturb B T hX hY).trans
        (Nat.add_le_add (cost_mono T (show F.atN k ≤ X k by rw [fx k hi]; exact inf_le_left)
          (show G.atN k ≤ Y k by rw [gy k hi]; exact inf_le_left)) le_rfl)
      have hD : (cost B (F.atN k) (G.atN k):ℝ) ≤ (cost T (X k) (Y k) : ℝ) +
          (cost (B-T) (X n ⊓ P) (Y n ⊓ Q) : ℝ) := by exact_mod_cast hC
      linarith only [hD,bound k lo hi]
    linarith only [estimate hr hl hx hd hk hb]
  · have ne : F.w n = 0 := by omega
    rw [ne,Nat.cast_zero]
    have gy' : (G.w n:ℝ) ≤ n := by exact_mod_cast gbound _ le_rfl
    nlinarith only [hr,ht,gy',mul_nonneg hr (Nat.cast_nonneg n : (0:ℝ) ≤ n),
      Nat.cast_nonneg (α := ℝ) (cost (B-T) (X n ⊓ P) (Y n ⊓ Q))]
end ChannelFlags
