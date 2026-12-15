import DiagonalDimension.Cons

/-! Inverse images of a small ball, tested only up to the active duration of each coordinate. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable {R : ℕ}

variable {S : Mask I (n+1)} {e z : I → ℝ} {a : A} {x : W A n}

def Contact (R : ℕ) (T : Mask I n) (e z : I → ℝ) (x : W A n) :=
  (∀ i, |D.B x i - z i| ≤ ((R:ℝ)+1)*e i) ∧
  ∀ j, ∀ i ∈ T j, e i ≤ Real.exp (-D.lengthAt T x i)

def smaller (a : A) (e : I → ℝ) := fun i => e i / |D.r a i|
def pull (a : A) (z : I → ℝ) := (z - D.b a) / D.r a

variable {D} (h : D.Contact R S e z (prepend a x))
include h

lemma Contact.first {i : I} (hi : i ∈ S 0) :
    e i ≤ |D.r a i| * Real.exp (-D.lengthAt (future S) x i) := by
  have he := h.2 0 i hi
  rwa [D.length_pre,travel,if_pos hi,neg_add,neg_neg,Real.exp_add,
    Real.exp_log (D.rpos a i)] at he

lemma Contact.next (hs : Antitone S) :
    D.Contact R (future S) (D.smaller a e) (D.pull a z) x := by
  constructor
  · intro i
    have he := h.1 i
    rw [D.B_pre,Pi.add_apply,Pi.mul_apply] at he
    have ht : D.B x i - D.pull a z i =
        (D.b a i + D.r a i * D.B x i - z i) / D.r a i := by
      simp only [pull,Pi.div_apply,Pi.sub_apply]
      field_simp [abs_pos.mp (D.rpos a i)]
      ring
    rw [ht,abs_div,smaller,←mul_div_assoc]
    exact div_le_div_of_nonneg_right he (D.rpos a i).le
  · intro j i hi
    rw [smaller,div_le_iff₀ (D.rpos a i),mul_comm]
    exact h.first (hs (Fin.zero_le j.succ) hi)

lemma Contact.active (hr : D.Radius R) {i : I} (hi : i ∈ S 0) :
    |D.b a i / D.r a i - z i / D.r a i| ≤ (2:ℝ)*R+1 := by
  rw [←sub_div,abs_div,div_le_iff₀ (D.rpos a i)]
  have hh := h.1 i
  rw [D.B_pre,Pi.add_apply,Pi.mul_apply] at hh
  have h₁ := mul_le_mul_of_nonneg_left (h.first hi)
    (show (0:ℝ) ≤ R+1 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (D.length_nn (future S) x i))) (D.rpos a i).le
  have h₃ := mul_le_mul_of_nonneg_left (Radius.cap D x hr i) (D.rpos a i).le
  rw [←abs_mul] at h₃
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show (0:ℝ) ≤ R+1 by positivity)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hh,abs_le.mp h₃,h₁,h₄]

end DIFS

end DiagonalDimension
