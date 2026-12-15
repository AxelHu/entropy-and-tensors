import ClockProjections.Repair

/-! The number of branches of a common prediction update depends on slots and the return palette, not the length of the observation. -/

noncomputable section
namespace ClockProjections
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

variable {T : Type*}

def alternatives (B : Frame ι) (U D : Finset (Row ι)) : Finset (Row ι × ι) :=
  (U.image (pull B) ∪ (D ×ˢ (univ : Finset ι)).image
    (fun p => defect B p.1 p.2)) ×ˢ univ

def width (U D : Finset (Row ι)) : ℕ :=
  (U.card + D.card * Fintype.card ι) * Fintype.card ι

lemma alternatives_card (B : Frame ι) (U D : Finset (Row ι)) :
    (alternatives B U D).card ≤ width U D := by
  rw [alternatives, width, card_product, card_univ]
  refine Nat.mul_le_mul_right _ ((card_union_le _ _).trans (Nat.add_le_add card_image_le
    (card_image_le.trans ?_)))
  rw [card_product,card_univ]

def Hit (x : T → Row ι) (a b : ι) (Q : ℝ) (D : Finset (Row ι))
    (A : Finset T) (t : T) : Prop :=
  ∃ d ∈ D, 1 ≤ Q * ‖d a - d b‖ ∧ ∃ s ∈ A, x s = d * x t

def MissBound (x : T → Row ι) (a b : ι) (Q : ℝ) (D : Finset (Row ι))
    (Ω : Finset T) (m : ℕ) : Prop :=
  ∀ A ⊆ Ω, (A.filter (fun t => ¬ Hit x a b Q D A t)).card ≤ m

def loss (U : Finset (Row ι)) (D : ℕ → Finset (Row ι)) (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => m n + width U (D n) * loss U D m n

def ceiling (P : ℝ) (n : ℕ) := P^(13^n : ℕ)

lemma ceiling_step (P : ℝ) (n : ℕ) :
    ceiling P (n+1) = ceiling (P^13) n := by
  simp only [ceiling,← pow_mul, pow_succ' (13:ℕ)]

lemma ceiling_tight {P δ : ℝ} {n : ℕ} (hp : 1 ≤ P) (hd : 0 ≤ δ)
    (h : ceiling P n ^ 8 * δ ≤ 1) : P^8 * δ ≤ 1 := by
  have hh : P ≤ ceiling P n := le_self_pow₀ hp (by positivity)
  have hp' : 0 ≤ P := zero_le_one.trans hp
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp' hh 8) hd).trans h

lemma empty_impossible {B : Frame ι} {x : Row ι} {J : Finset ι} {a : ι} {P δ : ℝ}
    (hp : 2 ≤ P) (h : Predicts B x P δ) (hd : P^8 * δ ≤ 1)
    (hf : Free B J) (he : J.card ≤ 0) (ha : 1 ≤ P * ‖x a‖) : False := by
  have hp' : 1 ≤ P := by linarith only [hp]
  have h₀ : 0 < P := zero_lt_one.trans_le hp'
  have hi : J = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero he)
  have hz : ∀ j, B a j = 0 := fun j => hf a j (by simp [hi])
  have hs : ‖x a‖ ≤ 1 / P^7 := by
    simpa only [error,fit,evalR,hz,zero_mul,sum_const_zero,sub_zero] using h.tight h₀ hd a
  have h₁ := ha.trans (mul_le_mul_of_nonneg_left hs h₀.le)
  rw [← mul_div_assoc,mul_one,one_le_div (by positivity : 0 < P^7)] at h₁
  have h₂ := pow_le_pow_right₀ hp' (by decide : 2 ≤ 7)
  nlinarith only [h₁,h₂,hp]

end ClockProjections
