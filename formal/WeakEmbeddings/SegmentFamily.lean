import WeakEmbeddings.Segment

/-! A bounded family of comparable copies still leaves an open subsegment free. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : Set F}

lemma segment_dist (x v : F) (hv : ‖v‖ = 1) (s t : ℝ) :
    dist (x+s • v) (x+t • v) = |s-t| := by
  rw [dist_add_left,dist_eq_norm,← sub_smul,norm_smul,hv,mul_one,Real.norm_eq_abs]

lemma shift_copy (p : Sim F) (x v : F) (s t : ℝ) :
    p.act (p.back (x+s • v) + t • p.U.symm v) = x+(s+p.r*t) • v := by
  rw [Sim.act,map_add,map_smul,LinearIsometryEquiv.apply_symm_apply,smul_add,← add_assoc]
  change p.act (p.back (x+s • v)) + p.r • t • v = _
  rw [Sim.act_back,add_smul,mul_smul,add_assoc]

lemma NoSegment.many [FiniteDimensional ℝ F] (ns : NoSegment Y)
    (cp : IsCompact Y) (ne : Y.Nonempty) {b : ℝ} (hb : 0 < b) (M : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (T : Finset (Sim F)), #T ≤ M →
    ∀ r : ℝ, 0 < r → (∀ p ∈ T, b*r ≤ p.r ∧ p.r ≤ r) →
    ∀ x v : F, ‖v‖ = 1 → ∃ t ∈ Set.Icc (0:ℝ) r,
      ∀ p ∈ T, ∀ y ∈ Y, δ * r ≤ dist (x+t • v) (p.act y) := by
  induction M with
  | zero =>
    refine ⟨1,one_pos,le_rfl,?_⟩
    intro T hT r hr _ x v _
    rw [show T = ∅ by simpa using hT]
    exact ⟨0,⟨le_rfl,hr.le⟩,by simp⟩
  | succ M ih =>
    obtain ⟨d,hd,hd',I⟩ := ih
    obtain ⟨δ,hδ,H⟩ := ns.hole cp ne (half_pos hd)
    refine ⟨min (d/2) (δ*b),lt_min (half_pos hd) (mul_pos hδ hb),
      (min_le_left _ _).trans (by linarith),?_⟩
    intro T hT r hr hC x v hv
    rcases T.eq_empty_or_nonempty with h|⟨p,hp⟩
    · exact ⟨0,⟨le_rfl,hr.le⟩,by simp [h]⟩
    obtain ⟨t,⟨ht,ht'⟩,h⟩ := I (T.erase p) (by rw [card_erase_of_mem hp];omega) r hr
      (fun _ h => hC _ (mem_of_mem_erase h)) x v hv
    let a := min t (r - d/2*r)
    have hc := hC p hp
    have ha : 0 ≤ a := le_min ht (by nlinarith)
    have ha' : t-d/2*r ≤ a := le_min (by nlinarith) (by linarith only [ht'])
    obtain ⟨s,⟨hs,hs'⟩,hsd⟩ := H (p.back (x+a • v)) (p.U.symm v)
      (by rw [LinearIsometryEquiv.norm_map,hv])
    have hu := mul_le_mul hc.2 hs' hs hr.le
    have hv' := mul_nonneg p.pos.le hs
    refine ⟨a+p.r*s,⟨add_nonneg ha hv',?_⟩,?_⟩
    · have : a ≤ r - d/2*r := min_le_right _ _
      linarith only [this,hu]
    intro q hq y hy
    by_cases he : q = p
    · subst q
      rw [← shift_copy,Sim.dist_act]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le).trans
        (by rw [mul_assoc,mul_comm δ]; exact mul_le_mul hc.1 (hsd y hy) hδ.le p.pos.le)
    have h₁ : a ≤ t := min_le_left _ _
    have h₂ := (h q (mem_erase.mpr ⟨he,hq⟩) y hy).trans
      (dist_triangle _ (x+(a+p.r*s) • v) _)
    rw [segment_dist _ _ hv] at h₂
    have h₃ : |t-(a+p.r*s)| ≤ d/2*r := abs_le.mpr
      ⟨by linarith only [h₁,hu],by linarith only [ha',hv']⟩
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le).trans
      (by linarith only [h₂,h₃])

end WeakEmbeddings
