import Pruning.Envelope

/-! Conversion of the geometric envelope into a power bound, including the boundary exponent. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

theorem trade {x q g a : ℝ} (hx : 0 < x) (hl : x ≤ 1)
    (hg : 1 ≤ g) (hq : 0 < q) (h1 : q < 1) (ha : 0 < a)
    (he : q ≤ (q/g)^a) : ∃ n : ℕ, q * (g^n * x + q^n) ≤ 2 * x^a := by
  have hg0 := zero_lt_one.trans_le hg
  have h0 := div_pos hq hg0
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near_of_lt_one hx hl h0
    ((div_lt_one hg0).mpr (h1.trans_le hg))
  have h : q^(n+1) ≤ x^a := by
    refine (pow_le_pow_left₀ hq.le he (n+1)).trans ?_
    rw [Real.rpow_pow_comm h0.le]
    exact Real.rpow_le_rpow (pow_nonneg h0.le _) hn.le ha.le
  have hv : g^n * x ≤ q^n := by
    rw [div_pow] at hn'
    rw [mul_comm]
    exact (le_div_iff₀ (pow_pos hg0 _)).mp hn'
  refine ⟨n,?_⟩
  rw [pow_succ'] at h
  linarith [mul_le_mul_of_nonneg_left hv hq.le]

variable {X : Type} [Fintype X]

theorem power_bound {μ : X → ℝ} {L : Mix (X → ℝ)}
    (hp : ∀ x, 0 ≤ μ x) (hm : mass μ univ = 1)
    (h : L.all (Good μ)) {q g a : ℝ} (hg : 1 ≤ g) (hq : 0 < q)
    (h1 : q < 1) (ha : 0 < a) (he : q ≤ (q/g)^a)
    (x : X) (S : Finset X)
    (ht : ∀ t : ℕ, probe L x S ≤ μ x * (g^t * mass μ S + q^t)) :
    q * probe L x S ≤ 2 * μ x * (mass μ S)^a := by
  rcases (mass_pos hp S).eq_or_lt with hz|hz
  · have ht' : probe L x S = L.avg (fun _ => 0) := by
      apply Mix.cong h
      intro ν hh
      simp [mass_zero hp hh hz.symm]
    simp [ht',Mix.const,←hz,Real.zero_rpow ha.ne']
  obtain ⟨n,en⟩ := trade hz ((mass_le hp S).trans_eq hm) hg hq h1 ha he
  refine (mul_le_mul_of_nonneg_left (ht n) hq.le).trans ?_
  rw [mul_left_comm q]
  exact (mul_le_mul_of_nonneg_left en (hp x)).trans_eq (by ring)

end Pruning
