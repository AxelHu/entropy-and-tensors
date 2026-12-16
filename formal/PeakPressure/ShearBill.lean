import PeakPressure.RealShear

/-! Replace the polynomial shear bound in a column by the normalized suffix sum. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

namespace Family
variable {L : Family ι} {s d n J R U C : ℝ} {w : List ι}

theorem soft_count {K : Set (ℝ × ℝ)} (r : 0 ≤ R)
    (hR : ∀ p ∈ K, ∀ q ∈ K, |p.2-q.2| ≤ R)
    (hw : L.terminal s n U w) (hj : 0 ≤ J) (hJ : ∀ i, |L.c i| ≤ dy (-L.A i) * J)
    {P : Finset (ℝ × ℝ)}
    (hp : separated P n) (x : ℝ) (hc : ∀ p ∈ P, L.column K w x p) :
    (P.card : ℝ) ≤ (R+J+1)*loadAt L.A L.B w * dy (up L.A L.B s w) := by
  have hl := load_one L.A L.B w
  have h0 := mul_nonneg (dy_pos (up L.A L.B s w)).le
    (mul_nonneg (add_nonneg r hj) (zero_le_one.trans hl))
  refine (count_column hp h0 ?_).trans ?_
  swap
  · have h1 := dy_mono (up_pos L.A L.B s w)
    rw [dy_zero] at h1
    linarith [one_le_mul_of_one_le_of_one_le hl h1]
  · intro p h q g
    obtain ⟨p',hp',rfl,he⟩ := hc p h
    obtain ⟨q',hq',rfl,he'⟩ := hc q g
    have hm : |p'.1-q'.1| ≤ dy (-depth L.A L.B w) := by
      rw [abs_sub_comm] at he'
      linarith [abs_sub_le p'.1 x q'.1]
    exact ⟨piece_scale hw hm, soft_height hw hj hJ r hm (hR p' hp' q' hq')⟩

theorem soft_budget {K : Set (ℝ × ℝ)} (cover : profile K d C) (r : 0 ≤ R)
    (hR : ∀ p ∈ K, ∀ q ∈ K, |p.2-q.2| ≤ R)
    (hw : L.terminal s n U w) (hj : 0 ≤ J) (hJ : ∀ i, |L.c i| ≤ dy (-L.A i) * J)
    (hs : 0 ≤ s) (hd : d ≤ 1) (hc₀ : 0 ≤ C)
    {P : Finset (ℝ × ℝ)} (hp : separated P n) (hc : ∀ p ∈ P, L.span K w p) :
    (P.card:ℝ) ≤ C * (R+J+1) * dy (s*(n+U)) * cuts (L.charge s d) w := by
  classical
  obtain ⟨F,hf,hg⟩ := cover _ (depth_pos L.A L.B w)
  let T : ℝ → Finset (ℝ × ℝ) := fun x => P.filter (L.column K w x)
  let b := (R+J+1)*loadAt L.A L.B w * dy (up L.A L.B s w)
  have hp' : ∀ p ∈ P, ∃ x ∈ F, p ∈ T x := by
    intro p hm
    obtain ⟨q,hq,rfl⟩ := hc p hm
    obtain ⟨x,hx,he⟩ := hg q hq
    exact ⟨x,hx,mem_filter.mpr ⟨hm,q,hq,rfl,he⟩⟩
  have ht : ∀ x ∈ F, ((T x).card:ℝ) ≤ b := by
    intro x _
    refine soft_count r hR hw hj hJ ?_ x ?_
    · intro p hm q hq
      exact hp p (mem_filter.mp hm).1 q (mem_filter.mp hq).1
    · intro p hm
      exact (mem_filter.mp hm).2
  refine (count_cover (fun _ => b) hp' ht).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hl := zero_le_one.trans (load_one L.A L.B w)
  have hb : 0 ≤ b := mul_nonneg (by positivity) (dy_pos _).le
  refine (mul_le_mul_of_nonneg_right hf hb).trans ?_
  have ht₁ := all_cuts L.A L.B s d hd w
  have ht₂ := mul_le_mul_of_nonneg_right (dy_mono (mul_le_mul_of_nonneg_left hw.2 hs))
    (cuts_nn (f:=L.charge s d) (fun _ _ => (dy_pos _).le) w)
  have ht₃ := mul_le_mul_of_nonneg_left (ht₁.trans ht₂)
    (show 0 ≤ C*(R+J+1) by positivity)
  rw [dy_add] at ht₃
  unfold b
  linarith only [ht₃]
end Family

end PeakPressure
