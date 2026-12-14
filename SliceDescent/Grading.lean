import SliceDescent.Triangle

/-! Triangular support with arbitrary multilinear blocks: passing to
leading terms separates the blocks without any degeneration argument. -/
namespace SliceDescent
open Finset Module
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {p q : I} {n : ℕ}

def simplex (I : Type*) [Fintype I] [DecidableEq I] (n : ℕ) : Finset (I → ℕ) :=
  (Fintype.piFinset fun _ : I => range n).filter fun a => ∑ i, a i = n-1

omit [DecidableEq I] in
lemma small_of_sum (hn : 0 < n) {a : I → ℕ} (hs : ∑ i, a i = n-1) (i : I) :
    a i < n := by
  have h := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

lemma simplex_mem (hn : 0 < n) {a : I → ℕ} : a ∈ simplex I n ↔ ∑ i, a i = n-1 :=
  ⟨fun h => (mem_filter.mp h).2,fun hs => mem_filter.mpr
    ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr (small_of_sum hn hs i),hs⟩⟩

variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup U] [Module K U] {A : Type*} [AddCommMonoid A]

def graded (n : ℕ) (c : ℕ → V →ₗ[K] U) (T : (I → ℕ) → (I → U) → A)
    (x : I → V) := ∑ a ∈ simplex I n, T a (fun i => c (a i) (x i))

theorem isolate (hn : 0 < n) {c : ℕ → V →ₗ[K] U} {T : (I → ℕ) → (I → U) → A}
    (hz : ∀ a (x : I → U) i, x i = 0 → T a x = 0)
    {B : I → Submodule K V} (hv : Vanish (graded n c T) B)
    {a : I → ℕ} (ha : ∑ i, a i = n-1) :
    Vanish (T a) (fun i => layer c (B i) (a i)) := by
  intro y hy
  choose x hx hw e using fun i => on_layer.mp (hy i)
  have h := hv x hx
  rw [graded,sum_eq_single_of_mem a ((simplex_mem hn).mpr ha)] at h
  · rw [← funext e]; exact h
  · intro b hb hne
    have hm : ∃ i, a i < b i := by
      by_contra! hc
      apply hne
      have hs := ((simplex_mem hn).mp hb).trans ha.symm
      exact funext fun i => (sum_eq_sum_iff_of_le (fun i _ => hc i)).mp hs i (mem_univ i)
    obtain ⟨i,hi⟩ := hm
    exact hz _ _ i (hw _ _ hi)

def coord (K : Type*) [Field K] {M : Type*} [AddCommGroup M] [Module K M]
    (n j : ℕ) : (Fin n → M) →ₗ[K] M :=
  if hj : j < n then LinearMap.proj ⟨j,hj⟩ else 0

lemma coord_lt (j : ℕ) (hj : j < n) (x : Fin n → U) :
    coord K n j x = x ⟨j,hj⟩ := by simp [coord,hj]

lemma coord_sum [FiniteDimensional K U] (B : Submodule K (Fin n → U)) :
    ∑ j ∈ range n, cod (layer (coord K n) B j) = cod B := by
  apply cod_sum
  · intro x hx
    exact funext fun j => by simpa [coord,j.isLt] using hx j
  · intro k hk x
    simp [coord,not_lt.mpr hk]
  · rw [finrank_pi_fintype]; simp

end
end SliceDescent
