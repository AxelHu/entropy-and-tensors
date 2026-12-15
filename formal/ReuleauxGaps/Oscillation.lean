import ReuleauxGaps.Remainder

/-! Infinite sign changes from the explicit kernel bands. -/

noncomputable section
open Set MeasureTheory
namespace ReuleauxGaps
set_option maxHeartbeats 900000

open Filter Topology
variable {P f : ℝ → ℝ}

theorem sign_changes
    (hm : Measurable f) (hf : Integrable f area) (hc : ContinuousOn f strip)
    (hp : Measurable P) (hb : ∀ s ∈ half, 1/5 ≤ s^2*P s ∧ s^2*P s ≤ 3/5)
    (ha : Narrow (scaled P))
    (hi : ∀ s ∈ strip, Integrable (fun t => W s t*f t) area)
    (he : ∀ s ∈ half, f s = ∫ t, W s t * f t ∂area)
    (h1 : ∀ s ∈ half, f s + (∫ t, B s t * f t ∂area) = 1)
    {b : ℝ} (hv : 0 < b) :
    (∃ s ∈ Ioo 0 b, 0 < f s) ∧ ∃ s ∈ Ioo 0 b, f s < 0 := by
  have hn := not_integrable hm hp hb ha he h1
  have hi' (s : ℝ) (hs : s ∈ strip) := abs_int hs (hi s hs)
  have big : 0 ≤ ∫ t, |f t| ∂area := integral_nonneg (fun t => abs_nonneg (f t))
  let M := 1 + 60/b^2 * ∫ t, |f t| ∂area
  have hM : 0 < M := by unfold M; positivity
  have h2 := row_grows hm hb ha hi' hn hM
  have h3 : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ strip := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨l,hl,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h2.and h3)
  change 0 < l at hl
  have hh (s : ℝ) (hs : s ∈ Ioo 0 l) : s ∈ strip := (hd hs).2
  have bad (c : ℝ) (hc' : |c| = 1) (hsgn : ∀ t ∈ Ioo 0 b, |f t| = c*f t) : False := by
    have hq (s : ℝ) (hs : s ∈ Ioo 0 l) : 9/10 * boundRow f s < |f s| := by
      have hs' := hh s hs
      have ht := remainder hb ha hf hs' hv hc' hsgn (hi _ hs') (he _ (strip_half hs'))
      have hg : M*s < boundRow f s := (hd hs).1
      unfold M at hg
      rw [show 60/b^2 = 10*(6/b^2) by ring] at hg
      linarith [hs.1]
    have hpos (s : ℝ) (hs : s ∈ Ioo 0 l) : 0 < |f s| :=
      (mul_pos (by norm_num : (0:ℝ) < 9/10) ((mul_pos hM hs.1).trans (hd hs).1)).trans (hq s hs)
    apply no_positive_test (l:=l) (c:=63/250) hl (hc.abs.mono (fun _ h => hh _ h))
      hpos (by norm_num)
    intro a d ha' had hdl x hx
    have hx' : x ∈ Ioo 0 l := ⟨ha'.trans_le hx.1,hx.2.trans_lt hdl⟩
    have hd' := hh d ⟨ha'.trans had,hdl⟩
    have h := integrated ha' had.le hd'.2 hx hc.abs (fun _ _ => abs_nonneg _) (hi' _ (hh x hx'))
    have h' := hq x hx'
    unfold boundRow at h'
    linarith
  constructor
  · by_contra! h
    exact bad (-1) (by norm_num) (fun t ht => by rw [abs_of_nonpos (h t ht),neg_one_mul])
  · by_contra! h
    exact bad 1 (by norm_num) (fun t ht => by rw [abs_of_nonneg (h t ht),one_mul])
