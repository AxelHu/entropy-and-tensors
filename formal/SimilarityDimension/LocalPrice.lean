import SimilarityDimension.Expose

/-! Transfer a two-sided estimate on a fresh guarded block to a whole word stopped at a random suffix. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Real
variable {k : ℕ} {t K : ℝ}

variable {N M b ℓ : ℕ}

def price (M : ℕ) (f : List A → ℝ) := mean (D.law M) (fun x => f (List.ofFn x))

def localPrice (n b : ℕ) (x w : List A) (f : List A → ℝ) :=
  mean (D.law n) (fun v => mean (D.law b) (fun u => f (x ++ segment v u w)))

lemma watch_price (t : ℝ) (f : List A → ℝ) :
    D.watch (M:=ℓ+(n+(b+k))) t k (fun w => f (List.ofFn w)) =
    mean (D.law ℓ) (fun x => mean (D.law k) (fun w =>
      mark (D.Crossing t (List.ofFn w)) * D.localPrice n b (List.ofFn x) (List.ofFn w) f)) := by
  rw [expose]
  simp_rw [arrange_eq]
  rfl

lemma enough_space (h : D.space M n b t) : n+b ≤ M := by
  have hh := mul_le_mul_of_nonneg_left D.low_high (show (0:ℝ) ≤ n+(b:ℝ) by positivity)
  have he := h.2
  unfold gap at he
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply le_of_mul_le_mul_right _ D.low_pos
  push_cast
  linarith [D.high_pos,h.1]

theorem local_price (h : D.space M n b t) (f g : List A → ℝ)
    (he : ∀ x w : List A, x.length+(n+(b+w.length)) = M → D.Crossing t w →
      D.localPrice n b x w f ≤ D.localPrice n b x w g) : D.price M f ≤ D.price M g := by
  unfold price
  rw [←D.watch_all h,←D.watch_all h (fun x => g (List.ofFn x))]
  refine sum_le_sum fun k hk => ?_
  have h₁ := D.enough_space h
  rw [mem_range] at hk
  obtain ⟨ℓ,rfl⟩ : ∃ ℓ, M = ℓ+(n+(b+k)) := ⟨M-(n+(b+k)),by omega⟩
  rw [D.watch_price,D.watch_price]
  refine mean_mono _ fun x => mean_mono _ fun w => ?_
  by_cases hw : D.Crossing t (List.ofFn w)
  · exact mul_le_mul_of_nonneg_left (he _ _ (by simp) hw) (mark_nn _)
  rw [mark_false hw,zero_mul,zero_mul]

lemma local_const (n b : ℕ) (x w : List A) (f : List A → ℝ) {c : ℝ}
    (h : ∀ v : W A n, ∀ u : W A b, f (x ++ segment v u w) = c) :
    D.localPrice n b x w f = c := by
  simp [localPrice,h]

lemma local_times (n b : ℕ) (x w : List A) (c : ℝ) (f : List A → ℝ) :
    D.localPrice n b x w (fun z => c*f z) = c*D.localPrice n b x w f := by
  simp [localPrice,mean_left]

def freq (M : ℕ) (P : List A → Prop) := D.price M (fun z => mark (P z))

lemma freq_nonneg (M : ℕ) (P : List A → Prop) : 0 ≤ D.freq M P :=
  mean_nn _ fun _ => mark_nn _

lemma freq_le {P Q : List A → Prop} (M : ℕ) (h : ∀ z, P z → Q z) :
    D.freq M P ≤ D.freq M Q := mean_mono _ fun _ => mark_mono (h _)

lemma price_times (M : ℕ) (c : ℝ) (P : List A → Prop) :
    D.price M (fun z => c * mark (P z)) = c * D.freq M P := by rw [price,mean_left]; rfl


lemma freq_diff (M : ℕ) (P Q : List A → Prop) :
    D.freq M (fun z => P z ∨ Q z) =
      D.freq M P + D.freq M (fun z => ¬P z ∧ Q z) := by
  unfold freq price
  rw [←mean_add]
  refine mean_eq _ fun x _ => ?_
  by_cases h : P (List.ofFn x) <;> simp [mark,h]

lemma freq_union (M : ℕ) (B P Q : List A → Prop) :
    D.freq M (fun z => B z ∧ (P z ∨ Q z)) =
      D.freq M (fun z => B z ∧ P z) + D.freq M (fun z => B z ∧ (¬P z ∧ Q z)) := by
  unfold freq price
  rw [←mean_add]
  refine mean_eq _ fun x _ => ?_
  by_cases h : P (List.ofFn x) <;> simp [mark,h]

lemma freq_compl (M : ℕ) (P : List A → Prop) :
    D.freq M (fun z => ¬P z) = 1-D.freq M P := by
  unfold freq price
  rw [←mean_const (D.law M) 1,←mean_sub]
  refine mean_eq _ fun x _ => ?_
  by_cases h : P (List.ofFn x) <;> simp [mark,h]

lemma freq_empty (M : ℕ) (P : List A → Prop) (h : ∀ z, ¬P z) : D.freq M P = 0 := by
  simp [freq,price,mark,h]

end SIFS

end SimilarityDimension
