import PlanarStar.AnchorPos
import PlanarStar.Connected

open Set Real
noncomputable section
namespace PlanarStar
set_option maxHeartbeats 750000

theorem Inside.coercive {a b c : ℝ} (h : Inside a b c) : (scene a b c).Strong := by
  let T := Icc (0:ℝ) 1
  let A := fun t : T => α₀ + t.val*(a-α₀)
  let B := fun t : T => β₀ + t.val*(b-β₀)
  let D := fun t : T => γ₀ + t.val*(c-γ₀)
  have ha (t : T) : Inside (A t) (B t) (D t) := by
    have hm : 0 ≤ t.val := t.2.1
    have hn : 0 ≤ 1-t.val := sub_nonneg.mpr t.2.2
    have hl (x u v w : ℝ) (h₁ : x < u) (h₂ : v < w) :
        x + t.val*(v-x) < u + t.val*(w-u) := by
      rcases eq_or_lt_of_le hm with he|he
      · simpa only [← he,zero_mul,add_zero] using h₁
      linarith [mul_pos he (sub_pos.mpr h₂),mul_nonneg hn (sub_nonneg.mpr h₁.le)]
    refine ⟨?_,hl _ _ _ _ inside₀.ab h.ab,hl _ _ _ _ inside₀.bc h.bc,?_⟩
    · simpa [A] using hl 0 α₀ 0 a inside₀.a0 h.a0
    · simpa [D] using hl γ₀ (π/2) c (π/2) inside₀.cp h.cp
  have hc := moving (a:=A) (b:=B) (c:=D)
      (by unfold A;fun_prop) (by unfold B;fun_prop) (by unfold D;fun_prop) ha
  let t₀ : T := ⟨0,le_rfl,zero_le_one⟩
  let t₁ : T := ⟨1,zero_le_one,le_rfl⟩
  have h₀ : (scene (A t₀) (B t₀) (D t₀)).Semi := by simpa [A,B,D,t₀] using anchor_semi
  letI : ConnectedSpace (↥T) := Subtype.connectedSpace (isConnected_Icc zero_le_one)
  have he := hc.everywhere (fun _ => scene_symmetric _ _ _) (fun t => (ha t).strong) t₀ h₀ t₁
  apply h.strong
  simpa [A,B,D,t₁] using he

end PlanarStar
