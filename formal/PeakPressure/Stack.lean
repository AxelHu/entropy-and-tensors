import PeakPressure.Tunnel

/-! Horizontal separated counts are supermultiplicative up to a fixed loss of scale. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

namespace Family
variable {L : Family ι} {K : Set (ℝ × ℝ)} {l U t e R r u : ℝ}

theorem stack_data (cur : L.continues K) (inK : L.closedUnder K)
    (hl : ∀ i, l ≤ L.A i) (hl0 : 0 < l)
    (ha : ∀ i, L.A i ≤ U) (hu : 0 ≤ U)
    (hR : ∀ p ∈ K, ∀ q ∈ K, |p.1-q.1| ≤ R)
    (hr : 1 ≤ r) (hsmall : R ≤ dy r / 4) (he : 0 ≤ e)
    (W : Finset (ℝ × ℝ)) (hw : sample K W e) :
    ∀ (t : ℝ), 0 ≤ t → ∀ P : Finset (ℝ × ℝ), sample K P t →
      ∃ Q : Finset (ℝ × ℝ), sample K Q (t+(e+r+U)) ∧ Q.card = W.card*P.card := by
  classical
  intro t ht P hp
  let s := t+(e+r+U)
  have hs : dy (-s) ≤ dy (-e)/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2), show (2:ℝ) = dy 1 by simp [dy], dy_scale]
    exact dy_mono (by unfold s;linarith)
  choose! w hw₁ hw₂ using tunnel cur hl hl0 ha hu hR (by linarith : 0 ≤ r) hsmall he
  let f := fun a : (ℝ × ℝ) × (ℝ × ℝ) => L.draw (w a.1) a.2
  have hsep : ∀ a ∈ W ×ˢ P, ∀ b ∈ W ×ˢ P, |(f a).1-(f b).1| ≤ dy (-s) → a = b := by
    rintro ⟨x,p⟩ ha' ⟨y,q⟩ hb' h
    obtain ⟨hx,hp'⟩ := mem_product.mp ha'
    obtain ⟨hy,hq'⟩ := mem_product.mp hb'
    change |(L.draw (w x) p).1-(L.draw (w y) q).1| ≤ _ at h
    have h₁ := hw₂ x (hw.2 x hx) p (hp.2 p hp')
    have h₂ := hw₂ y (hw.2 y hy) q (hp.2 q hq')
    have hxy := hw.1 x hx y hy (abs_sub_le_iff.mpr (by
      obtain ⟨_,_⟩ := abs_sub_le_iff.mp h₁
      obtain ⟨_,_⟩ := abs_sub_le_iff.mp h₂
      obtain ⟨_,_⟩ := abs_sub_le_iff.mp h
      constructor <;> linarith))
    subst y
    refine Prod.ext rfl (hp.1 p hp' q hq' ?_)
    rw [L.horiz_back (w x) p q]
    refine (mul_le_mul_of_nonneg_left h (dy_pos _).le).trans ?_
    rw [dy_scale]
    exact dy_mono (by unfold s;linarith [hw₁ x (hw.2 x hx)])
  have hi : Set.InjOn f ↑(W ×ˢ P) := fun a he₁ b he₂ h =>
    hsep a he₁ b he₂ (by rw [h,sub_self,abs_zero];exact (dy_pos _).le)
  refine ⟨(W ×ˢ P).image f,⟨?_,?_⟩,by rw [card_image_iff.mpr hi,card_product]⟩
  · intro p hv q hv' h
    obtain ⟨a,h₁,rfl⟩ := mem_image.mp hv
    obtain ⟨b,h₂,rfl⟩ := mem_image.mp hv'
    exact congrArg f (hsep a h₁ b h₂ h)
  intro p hv
  obtain ⟨a,h₁,rfl⟩ := mem_image.mp hv
  exact inside inK _ (hp.2 _ (mem_product.mp h₁).2)

end Family

end PeakPressure
