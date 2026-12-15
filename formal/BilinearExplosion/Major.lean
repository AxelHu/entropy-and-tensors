import BilinearExplosion.Profile

noncomputable section
namespace BilinearExplosion.Peak

variable {l β d g h x y s F b k K u v z φ a A C ν H R : ℝ}

open Finset
open scoped Classical
variable {D : Finset ℝ} {n : ℝ → ℕ} {κ : ℝ → ℝ}
variable (p : Profile l β d s D n κ F b k K φ)
include p

lemma Profile.unit0 (hx : x ∈ D) : 0 ≤ unit x :=
  mul_nonneg (p.lower x hx) (sub_nonneg.mpr (p.upper x hx))

lemma Profile.surcharge (hx : x ∈ D) :
    (l-(n x:ℝ))*(n x:ℝ)*unit x ≤
      ∑ y ∈ D, (n x:ℝ)*(n y:ℝ)*(debit x y + debit y x) := by
  have he : ∑ y ∈ D, (if x = y then (0:ℝ) else (n y:ℝ)) = l-(n x:ℝ) := by
    simp_rw [show ∀ y, (if x = y then (0:ℝ) else (n y:ℝ)) =
        (n y:ℝ) - (if x = y then (n y:ℝ) else 0) by
      intro y; split <;> simp]
    simp [sum_sub_distrib,p.length,hx]
  rw [←he,sum_mul,sum_mul]
  apply sum_le_sum
  intro y hy
  split
  · subst y; simp [debit]
  rw [mul_comm _ (n x:ℝ)]
  gcongr
  exact charge_pair (p.upper y hy) (p.lower y hy) ‹x ≠ y›

theorem Profile.charge :
    ∑ x ∈ D, (l-(n x:ℝ))*(n x:ℝ)*unit x ≤ 2*toll D n := by
  apply (sum_le_sum (fun x hx => p.surcharge hx)).trans
  simp_rw [mul_add,sum_add_distrib]
  rw [sum_comm (f:=fun x y => (n x:ℝ)*(n y:ℝ)*debit y x)]
  simp_rw [show ∀ x y, (n y:ℝ)*(n x:ℝ)*debit x y =
    (n x:ℝ)*(n y:ℝ)*debit x y by intros; ring]
  rw [toll,two_mul]

lemma Profile.pos : 0 < best l β := by
  have h₁ : 2 ≤ l := by rcases p.width with a|a|a|a <;> linarith
  have h₂ : 0 < β ∧ β ≤ 1 := by rcases p.parity with a|a <;> constructor <;> linarith
  have h₃ : 0 < l+1-β := by linarith
  exact div_pos (pow_pos h₂.1 _) (by linarith)

theorem Profile.major (hφ : best l β ≤ φ) : ∃ x ∈ D, l-(n x:ℝ) < 2*β := by
  by_contra! h
  have he : 2*β * activity D n ≤ 2*toll D n := by
    apply le_trans _ p.charge
    rw [activity,mul_sum]
    apply sum_le_sum
    intro x hx
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h x hx)
      (Nat.cast_nonneg _)) (p.unit0 hx)
  linarith only [p.primary,he,hφ,p.pos]


end BilinearExplosion.Peak
end
