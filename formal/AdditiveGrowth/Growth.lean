import AdditiveGrowth.Pencils
import AdditiveGrowth.Power
import AdditiveGrowth.Petridis
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Uniform scale-local power growth with a one-sided progression-avoidance assumption. -/

noncomputable section
namespace AdditiveGrowth
open Finset
open scoped Classical Pointwise

variable {E : Type*} [NormedAddCommGroup E]

lemma image_le (A C : Finset E) (j : ℕ) :
    (A ×ˢ C).image (sensor j) ⊆ C + (j • A) := by
  intro x hx
  obtain ⟨⟨a,c⟩,h,rfl⟩ := mem_image.mp hx
  exact mem_add.mpr ⟨c,(mem_product.mp h).2,j • a,
    nsmul_mem_nsmul (mem_product.mp h).1,rfl⟩

lemma pencils_upper {A C : Finset E} {q : ℝ} (ha : A.Nonempty) (hc : C.Nonempty)
    (hq : 1 ≤ q) (hu : ∀ j : ℕ, (#(C + j • A):ℝ) ≤ q ^ j * #C) (m : ℕ) :
    (∑ j ∈ range (m+1), Real.log #((A ×ˢ C).image (sensor j))) ≤
      (#(range (m+1)) : ℝ) * Real.log #C + ((m:ℝ)+1)^2 * Real.log q := by
  have hp : (0:ℝ) < #C := by exact_mod_cast card_pos.mpr hc
  have hq' : 0 < q := zero_lt_one.trans_le hq
  calc
    _ ≤ ∑ _ ∈ range (m+1), (Real.log #C + ((m:ℝ)+1) * Real.log q) := by
      refine sum_le_sum fun j hj => ?_
      have h : (#((A ×ˢ C).image (sensor j)) : ℝ) ≤ q ^ j * #C :=
        (show _ ≤ (#(C+j•A):ℝ) by exact_mod_cast card_le_card (image_le A C j)).trans (hu j)
      have h' : (0:ℝ) < #((A ×ˢ C).image (sensor j)) := by
        exact_mod_cast card_pos.mpr ((ha.product hc).image (sensor j))
      refine (Real.log_le_log h' h).trans ?_
      rw [Real.log_mul (by positivity) hp.ne',Real.log_pow,add_comm]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (mem_range.mp hj).le) (Real.log_nonneg hq))
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]; ring

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem log_growth (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0:ℝ), ∀ (ρ : ℝ) (A B : Finset E), A.Nonempty → B.Nonempty →
      separated A ρ → rejects B m ε ρ →
      Real.log #B + c * Real.log #A ≤ Real.log #(B+A) := by
  obtain ⟨N,hn,ht⟩ := sensors (E := E) m hε
  refine ⟨weight N / ((m:ℝ)+1)^2,by unfold weight; positivity,?_⟩
  intro ρ A B ha hb hsep hr
  obtain ⟨C,hcB,hc,hU⟩ := simultaneous_dilates hb A
  have hb' : (0:ℝ) < #B := by exact_mod_cast card_pos.mpr hb
  have hba : (0:ℝ) < #(B+A) := by exact_mod_cast card_pos.mpr (hb.add ha)
  have hq : 1 ≤ (#(B+A) : ℝ) / #B :=
    (one_le_div hb').mpr (by exact_mod_cast card_le_card_add_right ha)
  have h : (#(range (m+1)):ℝ) * Real.log #C + weight N * Real.log #A ≤
      (#(range (m+1)):ℝ) * Real.log #C + ((m:ℝ)+1)^2 * Real.log (#(B+A) / (#B:ℝ)) := by
    have h₀ := pencils_upper ha hc hq hU m
    refine le_trans ?_ h₀
    refine tests_gain (g := sensor) (L := range (m+1)) hn hc ?_ ha ?_
    · intro i _ x y z h
      exact add_right_cancel (show y + i • x = z + i • x from h)
    · intro D hd hh
      refine ht D C ρ (fun x hx y hy => hsep x (hd hx) y (hd hy)) ?_ hh
      intro b hbc v hv hρ
      obtain ⟨j,hj,h⟩ := hr b (hcB hbc) v hv hρ
      exact ⟨j,hj,fun b' hb'' => h b' (hcB hb'')⟩
  have h' := le_of_add_le_add_left h
  rw [Real.log_div hba.ne' hb'.ne'] at h'
  rw [add_comm,← le_sub_iff_add_le,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  rwa [mul_comm _ (((m:ℝ)+1)^2)]

theorem scale_growth (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0:ℝ), ∀ (ρ : ℝ) (A B : Finset E), A.Nonempty → B.Nonempty →
      separated A ρ → rejects B m ε ρ →
      (#B : ℝ) * (#A : ℝ) ^ c ≤ #(B+A) := by
  obtain ⟨c,hc,hg⟩ := log_growth (E := E) m hε
  refine ⟨c,hc,?_⟩
  intro ρ A B ha hb hsep hr
  have ha' : (0:ℝ) < #A := by exact_mod_cast card_pos.mpr ha
  have hb' : (0:ℝ) < #B := by exact_mod_cast card_pos.mpr hb
  have hba : (0:ℝ) < #(B+A) := by exact_mod_cast card_pos.mpr (hb.add ha)
  rw [← Real.log_le_log_iff (by positivity) hba,Real.log_mul hb'.ne' (by positivity),
    Real.log_rpow ha']
  exact hg ρ A B ha hb hsep hr

end AdditiveGrowth
