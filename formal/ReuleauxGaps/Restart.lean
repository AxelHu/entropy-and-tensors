import ReuleauxGaps.Linear

/-! A one-sided sign suffices for absolute convergence at the endpoint. -/

noncomputable section
open Set MeasureTheory
namespace ReuleauxGaps
set_option maxHeartbeats 900000

open Filter Topology
variable {P f : ℝ → ℝ}

lemma absolute_cost {s : ℝ} (hi : Integrable (fun t => B s t*f t) area) :
    Integrable (fun t => B s t*|f t|) area := by
  apply hi.abs.congr
  filter_upwards with t
  rw [abs_mul,abs_of_nonneg (B_nonneg _ _)]

lemma bounded_row (hf : Integrable f area)
    (hb : ∀ s ∈ half, 1/5 ≤ s^2*P s ∧ s^2*P s ≤ 3/5)
    (ha : Narrow (scaled P))
    (hi : ∀ s ∈ half, Integrable (fun t => B s t*f t) area)
    (h1 : ∀ s ∈ half, f s + (∫ t, B s t * f t ∂area) = 1)
    {b c : ℝ} (hv : 0 < b) (hc : |c| = 1)
    (hsgn : ∀ t ∈ Ioo 0 b, |f t| = c*f t) :
    ∃ M : ℝ, 0 < M ∧ ∀ s ∈ strip, s < b → (∫ t, B s t*|f t| ∂area) ≤ M := by
  let E := fun t => 2*(B 0.001 t*|f t|)+ (6/b^2 * 0.001)*|f t|
  have hm : (0.001:ℝ) ∈ strip := ⟨by norm_num, by norm_num⟩
  have ei : Integrable E area := ((absolute_cost (hi _ (strip_half hm))).const_mul 2).add
    (hf.abs.const_mul _)
  have en (t : ℝ) : 0 ≤ E t := by
    have h := B_nonneg 0.001 t
    unfold E;positivity
  refine ⟨1 + ∫ t, E t ∂area,add_pos_of_pos_of_nonneg zero_lt_one
    (integral_nonneg (fun _ => en _)),?_⟩
  intro s hs hsb
  have hv' := hi s (strip_half hs)
  have row : (∫ t, B s t*|f t| ∂area) ≤ c * (∫ t, B s t*f t ∂area) + ∫ t, E t ∂area := by
    rw [← integral_const_mul,← integral_add (hv'.const_mul c) ei]
    apply integral_mono_ae (absolute_cost hv') ((hv'.const_mul c).add ei)
    filter_upwards [ae_half] with t ht
    dsimp only [Pi.add_apply]
    by_cases h : t < b
    · rw [show B s t*|f t| = c * (B s t*f t) by rw [hsgn t ⟨ht.1,h⟩];ring]
      exact le_add_of_nonneg_right (en t)
    have h' : -(c*f t) ≤ |f t| := by
      calc
        _ ≤ |c*f t| := neg_le_abs _
        _ = |f t| := by rw [abs_mul,hc,one_mul]
    have hpos := W_pos hs.1 hs.2.le ⟨ht.1,ht.2.le⟩
    have hu := W_remote hb ha hm ht hv (not_lt.mp h)
    have hflat : B s t ≤ B 0.001 t+3/b^2*0.001 := by
      unfold W at hpos hu
      linarith
    unfold E
    rw [show 6/b^2 = 2*(3/b^2) by ring]
    linarith only [mul_le_mul_of_nonneg_left h' (B_nonneg s t),
      mul_le_mul_of_nonneg_right hflat (abs_nonneg (f t))]
  have he := congrArg (fun r : ℝ => c*r) (h1 s (strip_half hs))
  dsimp only at he
  have hc' := hsgn s ⟨hs.1,hsb⟩
  linarith [abs_nonneg (f s),le_abs_self c]
