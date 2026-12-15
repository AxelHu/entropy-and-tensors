import PolygonStar.Signed

/-! The constant potential charge recovers the sharp chordal
energy bound. The supporting tangent of tan is strict. -/
noncomputable section
namespace PolygonStar
open Real Finset PlanarStar
set_option maxHeartbeats 1300000

private lemma mvt {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ π/4) (hab : a < b) :
    (1/cos a ^ 2)*(b-a) < tan b-tan a ∧
    tan b-tan a < (1/cos b ^ 2)*(b-a) := by
  have hp (x : ℝ) (h : x ∈ Set.Icc a b) : 0 < cos x :=
    (acute (ha.trans h.1) (h.2.trans hb)).1
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope tan (fun t => 1/cos t ^2) hab
    (fun y hy => (hasDerivAt_tan (hp y hy).ne').continuousAt.continuousWithinAt)
    (fun y hy => hasDerivAt_tan (hp y (Set.Ioo_subset_Icc_self hy)).ne')
  have h₀ := hp a ⟨le_rfl,hab.le⟩
  have h₁ := hp x ⟨hx.1.le,hx.2.le⟩
  have h₂ := hp b ⟨hab.le,le_rfl⟩
  have h₃ := cos_lt_cos_of_nonneg_of_le_pi ha (by linarith [hx.2]) hx.1
  have h₄ := cos_lt_cos_of_nonneg_of_le_pi (ha.trans hx.1.le) (by linarith) hx.2
  rw [← lt_div_iff₀ (sub_pos.mpr hab),← div_lt_iff₀ (sub_pos.mpr hab),← he]
  exact ⟨one_div_lt_one_div_of_lt (sq_pos_of_pos h₁)
      ((sq_lt_sq₀ h₁.le h₀.le).mpr h₃),
    one_div_lt_one_div_of_lt (sq_pos_of_pos h₂)
      ((sq_lt_sq₀ h₂.le h₁.le).mpr h₄)⟩

lemma tangent_strict {x a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ π/4)
    (hx : 0 ≤ x) (hx' : x ≤ π/4) (hne : x ≠ a) :
    tan a + (1/cos a ^ 2)*(x-a) < tan x := by
  rcases lt_or_gt_of_ne hne with h|h
  · linarith only [(mvt hx ha' h).2]
  · linarith only [(mvt ha hx' h).1]

namespace Tour
variable {n : ℕ} (g : Tour n)

lemma pure_bound (p : Fin n → ℝ) (hm : ∑ i,p i = 1) :
    gram chord g.angles p ≤ 2/(∑ i ∈ range n, tan (turn (g.u i) (g.u (i+1)))) := by
  let b := 2/(∑ i ∈ range n, tan (turn (g.u i) (g.u (i+1))))
  let q := g.coefficients b 0 0
  have hq : ∑ i,q i = 1 := by
    have he := g.evaluates b 0 0 (fun _ => 1) rfl
    simp only [mul_one] at he
    unfold q; rw [he,total]
    simp only [fixed_charge,Aterm,along,zero_mul,mul_zero,add_zero,
        ← sum_div,← sum_mul]
    unfold b
    rw [mul_div_cancel₀ _ g.slopes.ne'];norm_num
  have he (j : Fin n) : ∑ i,q i*chord (g.angles i) (g.angles j) = b := by
    unfold q
    rw [g.evaluates b 0 0 (fun t => chord t (g.angles j)) (by
      rw [g.close];simp only [chord,show g.u 0+2*π-g.angles j = (g.u 0-g.angles j)+2*π
        by ring,show (g.u 0-g.angles j+2*π)/2=(g.u 0-g.angles j)/2+π by ring,sin_add_pi,abs_neg])]
    simpa [testAt,along] using g.reproduces b 0 0 j
  have hp := compare g.angles p q (fun _ => b) (hq.trans hm.symm) he
  rw [← sum_mul,← sum_mul,hq,hm] at hp
  change _ ≤ b
  unfold gram
  linarith only [hp]

lemma unique_angles (hn : 3 ≤ n) (p : Fin n → ℝ) (hm : ∑ i,p i = 1)
    (h : sharp n ≤ gram chord g.angles p) :
    ∀ i : Fin n, g.angles i = g.u 0 + 2*((i.val:ℝ)*(π/n)) := by
  obtain ⟨ha,ha'⟩ := phase_bounds hn
  let t := fun i => turn (g.u i) (g.u (i+1))
  let l := fun i => tan (phase n) + (1/cos (phase n)^2)*(t i-phase n)
  have hl (i) (hi : i ∈ range n) : l i ≤ tan (t i) := by
    obtain ⟨h₁,h₂⟩ := g.step (mem_range.mp hi)
    by_cases h₀ : t i = phase n
    · simp [l,h₀]
    exact (tangent_strict ha.le ha'.le h₁ h₂ h₀).le
  have h₀ : ∑ i ∈ range n,l i = (n:ℝ)*tan (phase n) := by
    simp only [l,t,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,card_range,
      nsmul_eq_mul,g.full,scale g.pos,sub_self,mul_zero,add_zero]
  have h₁ : ∑ i ∈ range n,tan (t i) ≤ ∑ i ∈ range n,l i := by
    rw [h₀]
    have hh := h.trans (g.pure_bound p hm)
    unfold sharp at hh
    have hp := tan_pos_of_pos_of_lt_pi_div_two ha (by linarith)
    have hn' := g.pos
    exact (div_le_div_iff_of_pos_left (by norm_num : (0:ℝ) < 2)
      (by positivity) g.slopes).mp hh
  have he := (sum_eq_sum_iff_of_le hl).mp (le_antisymm (sum_le_sum hl) h₁)
  have hs (i : ℕ) (hi : i < n) : g.u (i+1)-g.u i = 2*(π/n) := by
    have et : t i = phase n := by
      by_contra hne
      obtain ⟨h₂,h₃⟩ := g.step hi
      exact (tangent_strict ha.le ha'.le h₂ h₃ hne).ne (he i (mem_range.mpr hi))
    unfold t turn phase at et
    rw [show π/(2*(n:ℝ)) = (π/n)/2 by ring] at et
    linarith
  intro i
  have hc := sum_congr (s₁:=range i.val) rfl (fun j hj => hs j ((mem_range.mp hj).trans i.isLt))
  rw [sum_range_sub,sum_const,card_range,nsmul_eq_mul] at hc
  unfold angles
  linarith
end Tour
end PolygonStar
