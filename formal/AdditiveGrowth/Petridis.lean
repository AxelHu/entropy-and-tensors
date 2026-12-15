import AdditiveGrowth.Fibre

/-! A common set with small growth under all nonnegative integral dilates. -/

noncomputable section
namespace AdditiveGrowth
open Finset
open scoped Classical Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {B A : Finset G}

lemma minimal_subset (hb : B.Nonempty) (A : Finset G) :
    ∃ C ⊆ B, C.Nonempty ∧ (#(C+A):ℝ) / #C ≤ (#(B+A):ℝ) / #B ∧
      ∀ D ⊆ C, #(C+A) * #D ≤ #(D+A) * #C := by
  let U := B.powerset.erase ∅
  have hu : B ∈ U := mem_erase.mpr ⟨hb.ne_empty,mem_powerset_self _⟩
  obtain ⟨C,hc,h⟩ := exists_min_image U (fun S => (#(S+A):ℝ) / #S) ⟨B,hu⟩
  obtain ⟨hne,hs⟩ := mem_erase.mp hc
  have hC := nonempty_iff_ne_empty.mpr hne
  have hcB := mem_powerset.mp hs
  refine ⟨C,hcB,hC,h B hu,?_⟩
  intro D hd
  obtain rfl | hD := D.eq_empty_or_nonempty
  · simp
  have hp : D ∈ U := mem_erase.mpr ⟨hD.ne_empty,
    mem_powerset.mpr (Subset.trans hd hcB)⟩
  have hc' : (0:ℝ) < #C := by exact_mod_cast card_pos.mpr hC
  have hd' : (0:ℝ) < #D := by exact_mod_cast card_pos.mpr hD
  exact_mod_cast (div_le_div_iff₀ hc' hd').mp (h D hp)

lemma word_growth (hb : B.Nonempty) (h : ∀ D ⊆ B, #(B+A) * #D ≤ #(D+A) * #B)
    (j : ℕ) : (#(B+j•A) : ℝ) ≤ ((#(B+A):ℝ) / #B) ^ j * #B := by
  have hb' : (0:ℝ) < #B := by exact_mod_cast card_pos.mpr hb
  induction j with
  | zero => simp
  | succ j ih =>
    apply le_of_mul_le_mul_right _ hb'
    calc
      _ = (#(j•A + B + A) : ℝ) * #B := by rw [succ_nsmul,add_left_comm,add_assoc]
      _ ≤ (#(B+A) : ℝ) * #(j•A+B) := by
        exact_mod_cast pluennecke_petridis_inequality_add (j•A) h
      _ ≤ (#(B+A) : ℝ) * (((#(B+A):ℝ) / #B) ^ j * #B) := by
        rw [add_comm (j • A)]
        exact mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)
      _ = _ := by rw [pow_succ]; field_simp

lemma simultaneous_dilates (hb : B.Nonempty) (A : Finset G) :
    ∃ C ⊆ B, C.Nonempty ∧ ∀ j : ℕ,
      (#(C+j•A):ℝ) ≤ ((#(B+A):ℝ) / #B) ^ j * #C := by
  obtain ⟨C,hcb,hc,hr,hm⟩ := minimal_subset hb A
  refine ⟨C,hcb,hc,fun j => (word_growth hc hm j).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr _) (Nat.cast_nonneg _)

end AdditiveGrowth
