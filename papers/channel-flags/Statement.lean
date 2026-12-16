import ChannelFlags

/-!
Standalone statements. The family of product readouts is allowed to
miss output directions, provided every nonzero input pair is seen.
-/

open Module Finset Real
namespace ChannelFlagTests

theorem interval {K U V W I : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (B : U →ₗ[K] V →ₗ[K] W) (D : I → Type*)
    [∀ i, DivisionRing (D i)] [∀ i, Algebra K (D i)]
    (u : ∀ i, U →ₗ[K] D i) (v : ∀ i, V →ₗ[K] D i) (p : ∀ i, W →ₗ[K] D i)
    (view : ∀ i x y, p i (B x y) = u i x * v i y)
    (sep : ∀ x y, x ≠ 0 → y ≠ 0 → ∃ i, u i x ≠ 0 ∧ v i y ≠ 0)
    (X : ℕ → Submodule K U) (Y : ℕ → Submodule K V)
    (mx : Monotone X) (my : Monotone Y) (sx : ∀ n, finrank K (X n) = n)
    (sy : ∀ n, finrank K (Y n) = n) {a b : ℕ} (ab : a ≤ b)
    (cheap : ∀ k : ℕ, a < k → k ≤ b →
      finrank K (Submodule.map₂ B (X k) (Y k)) + 2 < 2*k) :
    b ≤ finrank K (Submodule.map₂ B (X a) (Y a)) :=
  ChannelFlags.interval B D u v p view sep X Y mx my sx sy ab cheap

theorem distribution {K U V W I : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (B : U →ₗ[K] V →ₗ[K] W) (D : I → Type*)
    [∀ i, DivisionRing (D i)] [∀ i, Algebra K (D i)]
    (u : ∀ i, U →ₗ[K] D i) (v : ∀ i, V →ₗ[K] D i) (p : ∀ i, W →ₗ[K] D i)
    (view : ∀ i x y, p i (B x y) = u i x * v i y)
    (sep : ∀ x y, x ≠ 0 → y ≠ 0 → ∃ i, u i x ≠ 0 ∧ v i y ≠ 0)
    (X : ℕ → Submodule K U) (Y : ℕ → Submodule K V)
    (mx : Monotone X) (my : Monotone Y) (sx : ∀ n, finrank K (X n) = n)
    (sy : ∀ n, finrank K (Y n) = n) :
    let d := fun n : ℕ => finrank K (Submodule.map₂ B (X (n+1)) (Y (n+1)))
    (∀ N, ∃ n ≥ N, 2*n ≤ d n) ∧
    ∀ N : ℕ, 1 ≤ N →
      ((Nat.log 2 N : ℝ) + 2 - (2:ℝ)^(Nat.log 2 N + 1) / N ≤
        ∑ n ∈ Ico 1 N, (d n : ℝ) / (n * ((n:ℝ)+1))) ∧
      ∀ r : ℝ, 1 ≤ r → r ≤ 2 →
        (∑ n ∈ Ico 1 N, (max 0 (log r + log ((n+1:ℕ):ℝ) - log (d n)) -
          max 0 (log r + log n - log (d n)))) ≤
          (Nat.log 2 N : ℝ) * log r +
            max 0 (log r + log N - log (↑(2^(Nat.log 2 N + 1):ℕ):ℝ)) :=
  ChannelFlags.optimal B D u v p view sep X Y mx my sx sy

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
      n ≤ finrank K (Submodule.map₂ B (X k) (Y k)) ∧
      2*k ≤ finrank K (Submodule.map₂ B (X k) (Y k)) + 2 :=
  ChannelFlags.peak B D u v p view sep X Y mx my n hn sx sy

theorem distance {K U V W I : Type*} [Field K]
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
    (bound : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      (finrank K (Submodule.map₂ T (X k) (Y k)) : ℝ) ≤ r*k+t) :
    (1-r/2)*n-r-t ≤ (finrank K (Submodule.map₂ (B-T) (X n) (Y n)) : ℝ) :=
  ChannelFlags.rigidity B D u v p view sep X Y mx my n hn sx sy T r t hr ht bound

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
    (bound : ∀ k : ℕ, 1 ≤ k → k ≤ n → (finrank K (Submodule.map₂ T (X k) (Y k)) : ℝ) ≤ r*k+t) :
    (1-r/2)*n-r-t ≤
      ((n:ℝ)-finrank K ↥(X n ⊓ P)) + ((n:ℝ)-finrank K ↥(Y n ⊓ Q)) +
      (finrank K (Submodule.map₂ (B-T) (X n ⊓ P) (Y n ⊓ Q)) : ℝ) :=
  ChannelFlags.slice_distance B D u v p view sep X Y mx my n hn sx sy T P Q r t hr hl ht bound

#print axioms slice_distance
#print axioms peak
#print axioms distance
#print axioms interval
#print axioms distribution

end ChannelFlagTests
