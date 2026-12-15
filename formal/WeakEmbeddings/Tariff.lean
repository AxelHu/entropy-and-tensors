import AffineEmbeddings.Reveal
import AffineEmbeddings.Pulse

/-! A finite information price for any missing or underrepresented continuation. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

open AdditiveGrowth
variable {Ω A B : Type*} {S : Finset Ω} {V : Finset A}

lemma real_card_pos (h : S.Nonempty) : 0 < (#S:ℝ) := by exact_mod_cast card_pos.mpr h

lemma avg_tariff (h : S.Nonempty) (f : Ω → A) (w : A → ℝ)
    (hw : ∀ v ∈ S.image f, 0 < w v) :
    entropy S f ≤ av S (fun x => -Real.log (w (f x))) + (∑ v ∈ S.image f, w v) - 1 := by
  have hp := real_card_pos h
  have hh : ∀ x ∈ S, cost S f x ≤
      -Real.log (w (f x)) + ((#S:ℝ) * w (f x)) / count S f (f x) - 1 := by
    intro x hx
    have hc := pos_count (mem_image_of_mem f hx)
    have hv := hw (f x) (mem_image_of_mem f hx)
    have ht := Real.log_le_sub_one_of_pos (div_pos (mul_pos hp hv) hc)
    rw [Real.log_div (mul_pos hp hv).ne' hc.ne',Real.log_mul hp.ne' hv.ne'] at ht
    rw [cost,Real.log_div hp.ne' hc.ne']
    linarith
  apply (av_le hh).trans
  rw [av_sub,av_add,av_const h]
  refine sub_le_sub ?_ le_rfl
  apply add_le_add le_rfl
  rw [av,rec_weight S f (fun v => (#S:ℝ)*w v),← mul_sum,mul_div_cancel_left₀ _ hp.ne']

def Rich (S : Finset Ω) (f : Ω → A) (V : Finset A) : Prop :=
  ∀ v ∈ V, (#S:ℝ) / (2*#V) ≤ count S f v

lemma poor_fee (h : S.Nonempty) {f : Ω → A} (hf : ∀ x ∈ S, f x ∈ V)
    (hp : ¬ Rich S f V) :
    entropy S f + (1-Real.log 2)/(2*#V) ≤ Real.log #V := by
  obtain ⟨b,hb,hbad⟩ : ∃ b ∈ V, count S f b < (#S:ℝ)/(2*#V) := by
    unfold Rich at hp; push Not at hp; exact hp
  have hv := real_card_pos (show V.Nonempty from ⟨b,hb⟩)
  have hs := real_card_pos h
  let w : A → ℝ := fun a => (1-pulse (a=b)/2) / (#V:ℝ)
  have hw (a : A) : 0 < w a := by
    apply div_pos _ hv
    unfold pulse
    split <;> norm_num
  have hw' (a : A) : -Real.log (w a) = Real.log #V + Real.log 2 * pulse (a=b) := by
    by_cases he : a = b
    · unfold w pulse; rw [if_pos he]
      norm_num [show (1:ℝ)-1/2=1/2 by norm_num,Real.log_div, hv.ne']
    simp [w,pulse,he]
  have hsum : ∑ a ∈ V, w a = 1 - 1/(2*#V) := by
    simp only [w,← sum_divide,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,pulse]
    rw [sum_ite_eq' _ b (fun _ => (1:ℝ)),if_pos hb]
    field_simp
  have hcount : av S (fun x => pulse (f x=b)) = count S f b / (#S:ℝ) := by
    unfold av pulse count fibre
    rw [sum_boole]
  have hb' : count S f b / (#S:ℝ) ≤ 1/(2*#V) :=
    (div_le_iff₀ hs).mpr (by rw [one_div,inv_mul_eq_div]; exact hbad.le)
  have hs' : ∑ a ∈ S.image f, w a ≤ 1 - 1/(2*#V) := hsum ▸
    sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hf) (fun a _ _ => (hw a).le)
  have hh := avg_tariff h f w (fun a _ => hw a)
  simp_rw [hw'] at hh
  rw [av_add,av_const h,av_mul,hcount] at hh
  have hu := mul_le_mul_of_nonneg_left hb' (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  rw [show (1-Real.log 2)/(2*(#V:ℝ)) = 1/(2*#V) - Real.log 2 * (1/(2*#V)) by ring]
  linarith only [hh,hs',hu]

end WeakEmbeddings
