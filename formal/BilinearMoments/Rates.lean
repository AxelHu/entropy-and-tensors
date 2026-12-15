import BilinearMoments.Triangle

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


variable {A : Submodule K (V →ₗ[K] X)} {B : Submodule K (V →ₗ[K] V →ₗ[K] X)}
  [FiniteDimensional K V] [FiniteDimensional K X] [Finite K]

/-- Slopes of any polygon dominating all the slice data suffice. -/
theorem slope_bound (h : Compatible A B) (S : Finset ι) (d u : ι → ℕ) (a : ι → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (he : ∀ i ∈ S, (u i:ℝ) = d i * a i)
    (hH : ∀ j, ∀ P : Submodule K X,
      finrank K (slice A P) ≤ (∑ i ∈ S, (u i - j*d i)) + j * finrank K P) :
    (finrank K B:ℝ) ≤ (∑ i ∈ S, d i * (a i*(a i-1)/2+1/8)) + loss (finrank K X) := by
  let H (j : ℕ) := ∑ i ∈ S, (u i - j*d i)
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (tableau_bound h H (fun j _ => hH j))
  unfold H at hh
  simp only [Nat.cast_sum,Nat.cast_add] at hh
  apply hh.trans
  apply add_le_add_left
  rw [sum_comm]
  exact sum_le_sum (fun i hi => slope_sum (ha i hi) _ _ _ (he i hi))

/-- One slope, i.e. a semistable representation. -/
theorem balanced_bound (h : Compatible A B) (a : ℝ) (ha : 0 ≤ a)
    (he : (finrank K A:ℝ) = finrank K X * a)
    (hs : ∀ P : Submodule K X, (finrank K (slice A P):ℝ) ≤ finrank K P * a) :
    (finrank K B:ℝ) ≤ finrank K A * (a-1)/2 + (finrank K X:ℝ)/8 + loss (finrank K X) := by
  have hp (j : ℕ) (P : Submodule K X) :
      finrank K (slice A P) ≤ finrank K A - j*finrank K X + j*finrank K P := by
    have ht := hs P
    have hg : (finrank K P:ℝ) ≤ finrank K X := by exact_mod_cast P.finrank_le
    rcases le_total a j with hj|hj
    · have h₀ : finrank K (slice A P) ≤ j*finrank K P := by
        have hx := ht.trans (mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _))
        rw [mul_comm] at hx
        exact_mod_cast hx
      omega
    have h₀ : finrank K (slice A P) + j*finrank K X ≤ finrank K A + j*finrank K P := by
      have hx := mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr hj)
      exact_mod_cast (show (finrank K (slice A P):ℝ) + j*finrank K X ≤
        finrank K A + j*finrank K P by nlinarith)
    omega
  have hh := slope_bound h ({()} : Finset Unit) (fun _ => finrank K X)
    (fun _ => finrank K A) (fun _ => a) (fun _ _ => ha) (fun _ _ => he)
    (fun j P => by simpa using hp j P)
  rw [sum_singleton] at hh
  rw [he]
  convert hh using 1
  ring


end BilinearMoments
end
