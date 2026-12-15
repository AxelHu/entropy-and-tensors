import AdditiveGrowth.Fibre

/-! Two entropy bounds and the gain from a missing child. -/

noncomputable section
namespace AdditiveGrowth
open Finset
open scoped Classical Pointwise

variable {Ω V : Type*}

lemma score_upper {S : Finset Ω} (hS : S.Nonempty) (g : Ω → V) :
    score S g ≤ (#S : ℝ) * Real.log #(S.image g) := by
  have hs : (0:ℝ) < #S := by exact_mod_cast card_pos.mpr hS
  have hy : (0:ℝ) < #(S.image g) := by exact_mod_cast card_pos.mpr (hS.image g)
  calc
    _ ≤ ∑ x ∈ S, ((#S / (#(S.image g) : ℝ)) / count S g (g x) - 1 +
            Real.log #(S.image g)) := by
      refine sum_le_sum fun x hx => ?_
      have hp := pos_count (mem_image_of_mem g hx)
      have h := Real.log_le_sub_one_of_pos (div_pos (div_pos hs hy) hp)
      rw [Real.log_div (div_pos hs hy).ne' hp.ne',Real.log_div hs.ne' hy.ne'] at h
      rw [cost,Real.log_div hs.ne' hp.ne']
      linarith
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,
        rec_weight S g (fun _ => (#S : ℝ) / #(S.image g))]
      simp only [sum_const,nsmul_eq_mul]
      field_simp
      ring

lemma part_score {C S : Finset Ω} (hC : C.Nonempty) (cs : C ⊆ S) (g : Ω → V) :
    score C g + (#C : ℝ) / #S * #(missed S C g) ≤ ∑ x ∈ C, cost S g x := by
  have hc : (0:ℝ) < #C := by exact_mod_cast card_pos.mpr hC
  have hs : (0:ℝ) < #S := by exact_mod_cast card_pos.mpr (hC.mono cs)
  have h : ∑ x ∈ C, (cost C g x - cost S g x) ≤
      ∑ x ∈ C, ((#C : ℝ) / #S * (count S g (g x) / count C g (g x)) - 1) := by
    refine sum_le_sum fun x hx => ?_
    have hp := pos_count (mem_image_of_mem g hx)
    have hq := pos_count (mem_image_of_mem g (cs hx))
    have H := Real.log_le_sub_one_of_pos (mul_pos (div_pos hc hs) (div_pos hq hp))
    rw [Real.log_mul (div_pos hc hs).ne' (div_pos hq hp).ne',
      Real.log_div hc.ne' hs.ne',Real.log_div hq.ne' hp.ne'] at H
    simp only [cost, Real.log_div hc.ne' hp.ne',Real.log_div hs.ne' hq.ne']
    linarith
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,
    show (∑ x ∈ C, count S g (g x) / count C g (g x)) =
      (#S : ℝ) - #(missed S C g) from eq_sub_of_add_eq (sum_seen S C g),
    mul_sub,div_mul_cancel₀ _ hs.ne'] at h
  unfold score
  linarith

lemma branch_score [DecidableEq Ω] {C D S : Finset Ω} (hC : C.Nonempty) (hD : D.Nonempty)
    (dis : Disjoint C D) (eq : C ∪ D = S) (g : Ω → V) :
    score C g + score D g + (#C : ℝ) / #S * #(missed S C g) ≤ score S g := by
  subst S
  have c := part_score hC (subset_union_left (s₁ := C) (s₂ := D)) g
  have d := part_score hD (subset_union_right (s₁ := C) (s₂ := D)) g
  have dn : (0:ℝ) ≤ (#D : ℝ) / #(C ∪ D) * #(missed (C ∪ D) D g) := by positivity
  unfold score at c d ⊢
  rw [sum_union dis]
  linarith

end AdditiveGrowth
