import AdditiveGrowth.Score

/-! The total information read by finitely many observation functions. -/

noncomputable section
namespace AdditiveGrowth
open Finset
open scoped Classical Pointwise

variable {X Y Z I : Type*}

def package (L : Finset I) (A : Finset X) (B : Finset Y) (g : I → X × Y → Z) :=
    ∑ i ∈ L, score (A ×ˢ B) (g i)

lemma prod_join {A C : Finset X} (hc : C ⊆ A) (B : Finset Y) :
    (C ×ˢ B) ∪ ((A \ C) ×ˢ B) = A ×ˢ B := by
  ext x
  simp only [mem_union,mem_product,mem_sdiff]
  exact ⟨fun h => h.elim (fun h' => ⟨hc h'.1,h'.2⟩) (fun h' => ⟨h'.1.1,h'.2⟩),
    fun h => (Classical.em (x.1 ∈ C)).elim
      (fun ha => Or.inl ⟨ha,h.2⟩) (fun ha => Or.inr ⟨⟨h.1,ha⟩,h.2⟩)⟩

lemma package_split {L : Finset I} {g : I → X × Y → Z}
    {A C F : Finset X} {B : Finset Y} (hb : B.Nonempty)
    (hc : C.Nonempty) (hc' : C ⊂ A) (hf : F ⊆ A)
    (he : ∀ x ∈ F, ∀ y ∈ B, ∃ i ∈ L, ∀ c ∈ C, ∀ b ∈ B, g i (c,b) ≠ g i (x,y)) :
    package L C B g + package L (A \ C) B g + (#C : ℝ) / #A * (#F * (#B : ℝ)) ≤
      package L A B g := by
  have hm : F ×ˢ B ⊆ L.biUnion (fun i => missed (A ×ˢ B) (C ×ˢ B) (g i)) := by
    intro p h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨i,hi,hg⟩ := he _ hx _ hy
    refine mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_product.mpr ⟨hf hx,hy⟩,?_⟩⟩
    intro hm'
    obtain ⟨⟨c,b⟩,h1,h2⟩ := mem_image.mp hm'
    exact hg c (mem_product.mp h1).1 b (mem_product.mp h1).2 h2
  have hcnt : (#F : ℝ) * #B ≤
      ∑ i ∈ L, (#(missed (A ×ˢ B) (C ×ˢ B) (g i)) : ℝ) := by
    have h := (card_le_card hm).trans card_biUnion_le
    rw [card_product] at h
    exact_mod_cast h
  have dis : Disjoint (C ×ˢ B) ((A \ C) ×ˢ B) := by
    refine disjoint_left.mpr fun x hx h' => ?_
    exact (mem_sdiff.mp (mem_product.mp h').1).2 (mem_product.mp hx).1
  have pos : (0:ℝ) < #B := by exact_mod_cast card_pos.mpr hb
  have ratio : (#C : ℝ) / #A = (#(C ×ˢ B) : ℝ) / #(A ×ˢ B) := by
    simp only [card_product,Nat.cast_mul]
    rw [mul_div_mul_right _ _ pos.ne']
  unfold package
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcnt (by positivity))) ?_
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib,ratio]
  exact sum_le_sum fun i _ => branch_score (hc.product hb)
    ((sdiff_nonempty.mpr hc'.2).product hb) dis (prod_join hc'.1 B) (g i)

lemma fee_cap {a c d : ℝ} (hc : 0 < c) (hd : 0 < d) (he : c + d = a) :
    a * Real.log a ≤ c * Real.log c + d * Real.log d + a := by
  have ha : 0 < a := by linarith
  have h₁ := Real.log_le_sub_one_of_pos (div_pos ha hc)
  rw [Real.log_div ha.ne' hc.ne'] at h₁
  have h₂ := Real.log_le_sub_one_of_pos (div_pos ha hd)
  rw [Real.log_div ha.ne' hd.ne'] at h₂
  have h₃ := mul_le_mul_of_nonneg_right h₁ hc.le
  have h₄ := mul_le_mul_of_nonneg_right h₂ hd.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hc.ne'] at h₃
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hd.ne'] at h₄
  nlinarith [congrArg (fun x => x * Real.log a) he]

end AdditiveGrowth
