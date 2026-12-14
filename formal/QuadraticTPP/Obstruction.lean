import QuadraticTPP.Prime
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Tactic.Ring

/-! Sums in a domain with ramification at a given integer. -/
namespace QuadraticTPP

variable {A : Type*} [CommRing A] [IsDomain A] {π : A}

omit [IsDomain A] in
lemma conjugate_dvd (σ : A ≃+* A) (e : Associated π (σ π)) (x : A) (n : ℕ) :
    π^n ∣ x ↔ π^n ∣ σ x := by
  rw [(e.pow_pow (n := n)).dvd_iff_dvd_left (c := σ x), ← map_pow]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨σ a, map_mul σ _ _⟩
  · rintro ⟨a, ha⟩
    refine ⟨σ.symm a, σ.injective ?_⟩
    rw [map_mul, σ.apply_symm_apply, ha]

lemma obstruction (σ : A ≃+* A) (h : Prime π) (e : Associated π (σ π))
    {p g k : ℕ} (hp : π ∣ (p : A)) (hg : Associated (g : A) (π^k))
    {ι : Type*} [Fintype ι] (s : ι → A) (hs : ∑ i, s i = (g : A))
    (hdiv : ∀ i, (g : A)^2 * p ∣ s i * σ (s i)) : False := by
  have d : π^(k+1) ∣ ∑ i, s i := by
    apply Finset.dvd_sum
    intro i _
    apply half h (conjugate_dvd σ e (s i)) k
    rw [pow_succ, mul_comm 2, pow_mul]
    exact (mul_dvd_mul (hg.symm.pow_pow).dvd hp).trans (hdiv _)
  rw [hs] at d
  exact impossible h k (d.trans hg.dvd)

end QuadraticTPP
