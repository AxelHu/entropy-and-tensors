import ChannelFlags.Theorems

/-! A finite peak and a quantitative distance from multiplication readouts. -/
open Finset
namespace ChannelFlags
set_option maxHeartbeats 1200000

open Module

noncomputable def through {K U : Type*} [Field K]
    [AddCommGroup U] [Module K U] (X : ℕ → Submodule K U) (mx : Monotone X)
    (n : ℕ) (hn : 0 < n) (sx : ∀ k ≤ n, finrank K (X k) = k) : Flag K U where
  atN k := X (min k n)
  mono _ _ h := mx (min_le_min h le_rfl)
  fin k := by
    haveI := Module.finite_of_finrank_pos (show 0 < finrank K (X n) by rwa [sx n le_rfl])
    exact Submodule.finiteDimensional_of_le (mx (min_le_right k n))
  step k := by
    rw [sx _ (min_le_right ..), sx _ (min_le_right ..)]
    omega

theorem peak {K U V W I : Type*} [Field K]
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
    (sy : ∀ k ≤ n, finrank K (Y k) = k) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧
      n ≤ cost B (X k) (Y k) ∧ 2*k ≤ cost B (X k) (Y k) + 2 := by
  classical
  let S := (Icc 1 n).filter (fun k => 2*k ≤ cost B (X k) (Y k) + 2)
  have ne : S.Nonempty := ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hn⟩,by omega⟩⟩
  let j := S.max' ne
  obtain ⟨hj,thePeak⟩ := mem_filter.mp (show j ∈ S from S.max'_mem ne)
  obtain ⟨lo,hi⟩ := mem_Icc.mp hj
  refine ⟨j,lo,hi,?_,thePeak⟩
  let F := through X mx n hn sx
  let G := through Y my n hn sy
  have hc : Cheap B F G j n := by
    intro k jk kn
    change cost B (X (min k n)) (Y (min k n)) + 2 <
      finrank K (X (min k n)) + finrank K (Y (min k n))
    rw [min_eq_left kn,sx _ kn,sy _ kn]
    by_contra! h
    exact jk.not_ge (S.le_max' k (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,kn⟩,by omega⟩))
  have px : 0 < F.w n := by
    change 0 < finrank K (X (min n n))
    rwa [min_self,sx n le_rfl]
  have C : Atlas B D := ⟨u,v,p,view,sep⟩
  have h := hc.interval C hi px
  change finrank K (Y (min n n)) ≤ cost B (X (min j n)) (Y (min j n)) at h
  rwa [min_self,sy n le_rfl,min_eq_left hi] at h

theorem finite_bound {K U V W I : Type*} [Field K]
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
    (r t : ℝ) (hr : 0 ≤ r) (ht : r ≤ 2)
    (bound : ∀ k : ℕ, 1 ≤ k → k ≤ n → (cost B (X k) (Y k) : ℝ) ≤ r*k+t) :
    (1-r/2)*n-r ≤ t := by
  obtain ⟨k,lo,hi,h₁,h₂⟩ := peak B D u v p view sep X Y mx my n hn sx sy
  have hx : (n:ℝ) ≤ cost B (X k) (Y k) := by exact_mod_cast h₁
  have hy : 2*(k:ℝ) ≤ (cost B (X k) (Y k):ℝ) + 2 := by exact_mod_cast h₂
  nlinarith only [bound k lo hi,mul_le_mul_of_nonneg_left hy hr,
    mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht)]
end ChannelFlags
