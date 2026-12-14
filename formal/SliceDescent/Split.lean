import SliceDescent.Array
import CyclicCovers.Staircase

/-! Scalar extension of trace twists. Only the trace sum is required:
the splitting matrix need not be proved invertible to obtain the upper bound. -/
namespace SliceDescent
open Finset Module
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L] {d n N : ℕ}
    {J : Type*} [Fintype J]
variable (b : Basis J K (Fin n → L)) [NeZero N] (σ : ZMod N → (L ≃ₐ[K] L))

def obs (j : ℕ) (t : ZMod N) : (J → L) →ₗ[L] L where
  toFun x := ∑ u, σ t (coord K n j (b u)) * x u
  map_add' x y := by simp [mul_add,sum_add_distrib]
  map_smul' r x := by simp [mul_sum,mul_left_comm]

def split (r : (Fin d → ℕ) → Fin d → ZMod N) (y : Fin d → J → L) :=
  ∑ a ∈ simplex (Fin d) n, ∑ t : ZMod N, ∏ i, obs b σ (a i) (r a i+t) (y i)

theorem trace_extension (hσ : ∀ a t x, σ (a+t) x = σ t (σ a x))
    (ℓ : L →ₗ[K] K) (hℓ : ∀ x, algebraMap K L (ℓ x) = ∑ t, σ t x)
    (r : (Fin d → ℕ) → Fin d → ZMod N) (y : Fin d → J → L) :
    extend L (coeffs b ℓ fun a i => σ (r a i)) y = split b σ r y := by
  unfold extend coeffs twisted graded split
  simp only [Algebra.smul_def,map_sum,sum_mul,hℓ,map_prod]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  change _ = ∏ i, ∑ u, σ (r a i+t) (coord K n (a i) (b u)) * y i u
  simp_rw [hσ]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun u _ => (prod_mul_distrib ..).symm

lemma ker_cost {V W : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    [AddCommGroup W] [Module L W] [FiniteDimensional L W] (g : V →ₗ[L] W) :
    cod (LinearMap.ker g) ≤ finrank L W := by
  have h := g.finrank_range_add_finrank_ker
  have hh := (LinearMap.range g).finrank_le
  unfold cod
  omega

def constraints (S : Finset (Fin n × ZMod N)) : (J → L) →ₗ[L] (S → L) :=
  LinearMap.pi fun u => obs b σ u.val.1 u.val.2

lemma split_cost {C : Fin d → Finset (Fin n × ZMod N)} (hn : 0 < n)
    {r : (Fin d → ℕ) → Fin d → ZMod N}
    (hC : ∀ (a : Fin d → ℕ) (ha : ∑ i, a i = n-1) (t : ZMod N),
       ∃ i, (⟨a i,small_of_sum hn ha i⟩,r a i+t) ∈ C i) :
    sr L (split b σ r) ≤ CyclicCovers.cost C := by
  let B (i : Fin d) := LinearMap.ker (constraints b σ (C i))
  have hv : Vanish (split b σ r) B := by
    intro y hy
    apply sum_eq_zero
    intro a ha
    apply sum_eq_zero
    intro t _
    obtain ⟨i,hi⟩ := hC a ((simplex_mem hn).mp ha) t
    apply prod_eq_zero (mem_univ i)
    have e : constraints b σ (C i) (y i) = 0 := hy i
    exact congrFun e ⟨_,hi⟩
  apply (sr_le hv).trans
  apply sum_le_sum
  intro i _
  simpa [B,finrank_pi] using ker_cost (constraints b σ (C i))

end
end SliceDescent
