import AdditiveGrowth.Expansion

/-! An almost progression doubles with a short ordinary progression at bounded resolution cost. -/

noncomputable section
namespace AdditiveGrowth
open Finset
open scoped Classical Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma line_gap (v : E) {i j : ℕ} (h : i ≠ j) :
    ‖v‖ ≤ dist (i • v) (j • v) := by
  rw [dist_eq_norm,← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ,
    ← sub_smul,norm_smul,Real.norm_eq_abs]
  have hh : 1 ≤ |(i:ℝ)-j| := by
    rcases lt_or_gt_of_ne h with h|h
    · rw [abs_of_neg (by exact sub_neg.mpr (by exact_mod_cast h))]
      linarith [show (i:ℝ)+1 ≤ j by exact_mod_cast h]
    · rw [abs_of_pos (by exact sub_pos.mpr (by exact_mod_cast h))]
      linarith [show (j:ℝ)+1 ≤ i by exact_mod_cast h]
  exact le_mul_of_one_le_left (norm_nonneg _) hh

omit [NormedSpace ℝ E] in
lemma separated_family {s : ℝ} (hs : 0 < s) (m : ℕ) (f : ℕ → E)
    (hf : ∀ i ≤ m, ∀ j ≤ m, i ≠ j → s ≤ dist (f i) (f j)) :
    separated ((range (m+1)).image f) s ∧ #((range (m+1)).image f) = m+1 := by
  have hh (i) (hi : i ∈ range (m+1)) (j) (hj : j ∈ range (m+1)) :=
    hf i (Nat.lt_succ_iff.mp (mem_range.mp hi)) j (Nat.lt_succ_iff.mp (mem_range.mp hj))
  constructor
  · intro x hx y hy h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact hh i hi j hj (ne_of_apply_ne _ h)
  · refine (card_image_iff.mpr ?_).trans (card_range _)
    intro i hi j hj h
    by_contra hn
    have hp := hh i hi j hj hn
    rw [h,dist_self] at hp
    exact hs.not_ge hp

lemma obstruction {Y : Set E} {m : ℕ} (h : ¬avoids Y m (1/4)) :
    ∃ (A B U : Finset E) (s : ℝ), 0 < s ∧ separated A s ∧ separated B s ∧
      ↑B ⊆ Y ∧ closeTo (B+A) U s ∧ #A = m+1 ∧ #B = m+1 ∧ #U ≤ 2*(m+1) := by
  unfold avoids at h
  push Not at h
  obtain ⟨b,_,v,hv,hg⟩ := h
  choose f hf hd using hg
  have hs : 0 < ‖v‖/2 := half_pos (norm_pos_iff.mpr hv)
  obtain ⟨ha,ha'⟩ := separated_family hs m (fun j => j • v)
    (fun i _ j _ hn => (half_le_self (norm_nonneg _)).trans (line_gap v hn))
  let g (i : ℕ) := if h : i ≤ m then f i h else b
  have hh (i : ℕ) (hi : i ≤ m) : dist (b+i • v) (g i) ≤ (1/4)*‖v‖ := by
    rw [show g i = f i hi from dif_pos hi]
    exact hd i hi
  obtain ⟨hb,hb'⟩ := separated_family hs m g (by
    intro i hi j hj hn
    have H := dist_triangle4 (b+i • v) (g i) (g j) (b+j • v)
    rw [dist_add_left,dist_comm (g j) (b+j • v)] at H
    linarith only [H,line_gap v hn,hh i hi,hh j hj])
  let U := (range (2*(m+1))).image (fun i => b + i • v)
  refine ⟨_,_,U,_,hs,ha,hb,?_,?_,ha',hb',card_image_le.trans (card_range _).le⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [show g i = f i hi' from dif_pos hi']
    exact hf _ _
  · intro x hx
    obtain ⟨x',hx',y,hy,rfl⟩ := mem_add.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj)
    refine ⟨b+(i+j) • v,mem_image.mpr ⟨i+j,mem_range.mpr (by omega),rfl⟩,?_⟩
    rw [add_smul,← add_assoc b,dist_add_right,dist_comm]
    linarith only [hh i hi',hs]

end AdditiveGrowth
