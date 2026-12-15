import AdditiveGrowth.Detection

/-! Recursive tests amplify conditional information into a power gain. -/

noncomputable section
namespace AdditiveGrowth
open Finset
open scoped Classical Pointwise

variable {X Y Z I : Type*} {L : Finset I} {B : Finset Y} {g : I → X × Y → Z}
    {N : ℕ} {A : Finset X}

theorem tests_lower (hn : 0 < N) (hb : B.Nonempty)
    (hg : ∀ i ∈ L, ∀ x, Function.Injective (fun b : Y => g i (x,b)))
    (ha : A.Nonempty) (hd : ∀ C ⊆ A, 1 < #C → Detects L B g N C) :
    (#A : ℝ) * (#L * #B * Real.log #B) + weight N * #B * (#A * Real.log #A) ≤
      package L A B g := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hl : 1 < #A
    · obtain ⟨C,hc,hs,hgain⟩ := detect_gain hb hn (hd A (Subset.refl _) hl)
      have hds := sdiff_ssubset hs.1 hc
      have hn' := sdiff_nonempty.mpr hs.2
      have hl' := ih C hs hc fun X hX => hd X (Subset.trans hX hs.1)
      have hr' := ih (A \ C) hds hn' fun X hX => hd X (Subset.trans hX hds.1)
      have he : (#C:ℝ) + #(A \ C) = #A := by
        exact_mod_cast (show #C + #(A \ C) = #A by
          rw [← card_union_of_disjoint disjoint_sdiff,union_sdiff_of_subset hs.1])
      have cost := fee_cap (by exact_mod_cast card_pos.mpr hc)
        (by exact_mod_cast card_pos.mpr hn') he
      have hw : 0 ≤ weight N * #B := by unfold weight; positivity
      have h₁ := mul_le_mul_of_nonneg_left cost hw
      have h₂ := congrArg (fun a : ℝ => a * (#L * #B * Real.log #B)) he
      linarith only [h₁,h₂,hl',hr',hgain]
    · have hpos := card_pos.mpr ha
      obtain ⟨x,rfl⟩ := card_eq_one.mp (show #A = 1 by omega)
      rw [singleton_base hg]
      simp only [card_singleton,Nat.cast_one,Real.log_one,one_mul,mul_zero,add_zero,le_refl]

theorem tests_gain (hn : 0 < N) (hb : B.Nonempty)
    (hg : ∀ i ∈ L, ∀ x, Function.Injective (fun b : Y => g i (x,b)))
    (ha : A.Nonempty) (hd : ∀ C ⊆ A, 1 < #C → Detects L B g N C) :
    (#L:ℝ) * Real.log #B + weight N * Real.log #A ≤
      ∑ i ∈ L, Real.log #((A ×ˢ B).image (g i)) := by
  have hm : package L A B g ≤
      ∑ i ∈ L, (#(A ×ˢ B) : ℝ) * Real.log #((A ×ˢ B).image (g i)) :=
    sum_le_sum fun i _ => score_upper (ha.product hb) _
  rw [← mul_sum,card_product,Nat.cast_mul] at hm
  have hpos : (0:ℝ) < (#A : ℝ) * #B := by
    exact mul_pos (by exact_mod_cast card_pos.mpr ha) (by exact_mod_cast card_pos.mpr hb)
  apply le_of_mul_le_mul_left _ hpos
  refine le_trans ?_ ((tests_lower hn hb hg ha hd).trans hm)
  exact le_of_eq (by ring)

end AdditiveGrowth
