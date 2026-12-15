import AdditiveGrowth.Score

/-! Finite uniform averaging. Empty populations are allowed except where explicitly excluded. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {Ω I V U : Type*} {S : Finset Ω} {I₀ : Finset I}

def av (S : Finset Ω) (f : Ω → ℝ) : ℝ := (∑ x ∈ S, f x) / #S

lemma av_congr {f g : Ω → ℝ} (h : ∀ x ∈ S, f x = g x) : av S f = av S g := by
  rw [av,av,sum_congr rfl h]

lemma av_le {f g : Ω → ℝ} (h : ∀ x ∈ S, f x ≤ g x) : av S f ≤ av S g := by
  exact div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

lemma av_add (S : Finset Ω) (f g : Ω → ℝ) :
    av S (fun x => f x + g x) = av S f + av S g := by
  rw [av,av,av,sum_add_distrib,add_div]

lemma av_sub (S : Finset Ω) (f g : Ω → ℝ) :
    av S (fun x => f x - g x) = av S f - av S g := by
  rw [av,av,av,sum_sub_distrib,sub_div]

lemma av_mul (S : Finset Ω) (c : ℝ) (f : Ω → ℝ) :
    av S (fun x => c*f x) = c * av S f := by
  rw [av,av,← mul_sum,mul_div_assoc]

lemma sum_divide (S : Finset Ω) (f : Ω → ℝ) (c : ℝ) :
    (∑ x ∈ S, f x) / c = ∑ x ∈ S, f x / c := by
  simp only [div_eq_mul_inv, sum_mul]

lemma av_div (S : Finset Ω) (c : ℝ) (f : Ω → ℝ) :
    av S (fun x => f x / c) = av S f / c := by
  rw [av,av,← sum_divide,div_right_comm]

lemma av_const (h : S.Nonempty) (c : ℝ) : av S (fun _ => c) = c := by
  have hp : 0 < (#S:ℝ) := by exact_mod_cast card_pos.mpr h
  rw [av,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ hp.ne']

lemma av_bound (h : S.Nonempty) {c : ℝ} {f : Ω → ℝ}
    (hf : ∀ x ∈ S, f x ≤ c) : av S f ≤ c :=
  (av_le (g := fun _ => c) hf).trans_eq (av_const h c)

lemma le_av (h : S.Nonempty) {c : ℝ} {f : Ω → ℝ}
    (hf : ∀ x ∈ S, c ≤ f x) : c ≤ av S f :=
  (av_const h c).symm.le.trans (av_le hf)

lemma av_nonneg {f : Ω → ℝ} (h : ∀ x ∈ S, 0 ≤ f x) : 0 ≤ av S f :=
  div_nonneg (sum_nonneg h) (Nat.cast_nonneg _)

lemma av_sum (S : Finset Ω) (J : Finset I) (f : Ω → I → ℝ) :
    av S (fun x => ∑ i ∈ J, f x i) = ∑ i ∈ J, av S (fun x => f x i) := by
  simp only [av,sum_comm (s := S),sum_divide]

lemma av_swap (S : Finset Ω) (J : Finset I) (f : Ω → I → ℝ) :
    av S (fun x => av J (f x)) = av J (fun i => av S (fun x => f x i)) := by
  simp only [av,← sum_divide]
  rw [sum_comm,div_right_comm]

lemma av_prod (S : Finset Ω) (J : Finset I) (f : Ω × I → ℝ) :
    av (S ×ˢ J) f = av S (fun x => av J (fun i => f (x,i))) := by
  simp only [av, sum_product,card_product,Nat.cast_mul,← sum_divide]
  rw [div_right_comm,div_div]

end AffineEmbeddings
