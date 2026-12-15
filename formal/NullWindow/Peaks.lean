import NullWindow.Phase

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}


variable {x y z E : ℝ} {c q j : ℕ} {f : ℕ → ℝ}

lemma peak_step (hE : 1 ≤ E) (hx : 0 < x) (hy : 0 < y)
    (hg : E^2*x*z ≤ y^2) (hc : x ≤ z ∨ y ≤ z) : E*x ≤ y := by
  rcases hc with h|h
  · have h1 := mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg E) hx.le)
    nlinarith only [hg,h1,hy]
  · have h1 := mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg E) hx.le)
    have h2 := mul_le_mul_of_nonneg_right (show E ≤ E^2 by nlinarith) hx.le
    apply h2.trans
    apply le_of_mul_le_mul_right _ hy
    nlinarith only [h1,hg]

lemma peak_left (hE : 1 ≤ E) (hp : ∀ i, 0 < f i)
    (hg : ∀ i, i+2 ≤ c → E^2*f (i+2)*f i ≤ f (i+1)^2)
    (hj : j+1 ≤ c) (hm : ∀ i ∈ Ico 1 c, f i * f (i+1) ≤ f j * f (j+1))
    {i : ℕ} (hi : 1 ≤ i) (hij : i < j) : E * f i ≤ f j := by
  have hh : E*f i ≤ f (i+1) ∧ f (i+1) ≤ f j := by
    apply Nat.decreasingInduction' (P := fun i => E*f i ≤ f (i+1) ∧ f (i+1) ≤ f j)
      (n := j-1) _ (by omega)
    · have h := hm (j-1) (mem_Ico.mpr (by omega))
      have he : j-1+1=j := by omega
      rw [he,mul_comm] at h
      have h1 := hg (j-1) (by omega)
      rw [he,show j-1+2=j+1 by omega,mul_right_comm] at h1
      rw [he]
      exact ⟨peak_step hE (hp _) (hp _) h1 (Or.inl (le_of_mul_le_mul_left h (hp _))),le_rfl⟩
    · intro a ha _ h
      have h1 := hg a (by omega)
      rw [mul_right_comm] at h1
      have h2 := (le_mul_of_one_le_left (hp (a+1)).le hE).trans h.1
      exact ⟨peak_step hE (hp _) (hp _) h1 (Or.inr h2),h2.trans h.2⟩
  exact hh.1.trans hh.2

lemma peak_right (hE : 1 ≤ E) (hp : ∀ i, 0 < f i)
    (hg : ∀ i, i+2 ≤ c → E^2*f (i+2)*f i ≤ f (i+1)^2)
    (hj : 1 ≤ j) (hm : ∀ i ∈ Ico 1 c, f i * f (i+1) ≤ f j * f (j+1))
    {i : ℕ} (hi : i+2 ≤ c) (hij : j ≤ i) : E * f (i+2) ≤ f (j+1) := by
  have hh : E*f (i+2) ≤ f (i+1) ∧ f (i+1) ≤ f (j+1) := by
    induction i,hij using Nat.le_induction with
    | base =>
      have h := hm (j+1) (mem_Ico.mpr (by omega))
      rw [mul_comm (f j)] at h
      exact ⟨peak_step hE (hp _) (hp _) (hg j hi) (Or.inl (le_of_mul_le_mul_left h (hp _))),le_rfl⟩
    | succ a _ ih =>
      have h := ih (by omega)
      have h2 := (le_mul_of_one_le_left (hp (a+2)).le hE).trans h.1
      exact ⟨peak_step hE (hp _) (hp _) (hg (a+1) hi) (Or.inr h2),h2.trans h.2⟩
  exact hh.1.trans hh.2

theorem two_peaks (hE : 1 ≤ E) (hp : ∀ i, 0 < f i)
    (hg : ∀ i, i+2 ≤ c → E^2*f (i+2)*f i ≤ f (i+1)^2) (hc : 2 ≤ c) :
    ∃ j ∈ Ico 1 c, E * (∑ i ∈ (Icc 1 c \ {j,j+1}), f i) ≤
      (c:ℝ)*(f j + f (j+1)) := by
  obtain ⟨j,hj,hm⟩ := exists_max_image (Ico 1 c) (fun i => f i * f (i+1))
    ⟨1,mem_Ico.mpr (by omega)⟩
  refine ⟨j,hj,?_⟩
  let s := Icc 1 c \ {j,j+1}
  have hcard : s.card ≤ c := by
    have := card_le_card (show s ⊆ Icc 1 c from sdiff_subset)
    rw [Nat.card_Icc] at this
    omega
  rw [mul_sum]
  refine (sum_le_card_nsmul s _ (f j + f (j+1)) ?_).trans ?_
  swap
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (add_pos (hp _) (hp _)).le
  intro i hi
  simp only [s,mem_sdiff,mem_Icc,mem_insert,mem_singleton] at hi
  rw [mem_Ico] at hj
  by_cases hij : i < j
  · exact (peak_left hE hp hg hj.2 hm hi.1.1 hij).trans (le_add_of_nonneg_right (hp _).le)
  have h := peak_right hE hp hg hj.1 hm (i := i-2) (by omega) (by omega)
  rw [show i-2+2=i by omega] at h
  exact h.trans (le_add_of_nonneg_left (hp _).le)


/-- All but two consecutive widths in the critical moment formula
have exponentially small total mass, with an explicit finite bound. -/
theorem two_widths (hq : 1 < q) (hc : 2 ≤ c) (m h t r : ℕ) :
    ∃ j ∈ Ico 1 c,
      (q:ℝ)^(1 + m*r.choose h/2) *
        (∑ i ∈ (Icc 1 c \ {j,j+1}), phaseMass q m (h+2) t r c i) ≤
      (c:ℝ)*(phaseMass q m (h+2) t r c j + phaseMass q m (h+2) t r c (j+1)) := by
  have h1 : (1:ℝ) ≤ q := by exact_mod_cast hq.le
  apply two_peaks (one_le_pow₀ h1) (mass_pos hq m (h+2) t r c) _ hc
  intro i hi
  refine le_trans ?_ (phase_gap hq hi m h t r)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (mass_pos hq _ _ _ _ _ _).le) (mass_pos hq _ _ _ _ _ _).le
  rw [←pow_mul]
  apply pow_le_pow_right₀ h1
  have := Nat.mul_le_mul_left m (Nat.choose_le_choose h (Nat.le_add_right r i))
  omega

end NullWindow
end
