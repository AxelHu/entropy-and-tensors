import SimilarityDimension.Sensors

/-! Each successful guarded exchange meets the same long-word exceptional set at one end. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Real
variable {k : ℕ} {t K : ℝ}

variable {N M b ℓ : ℕ}

variable {c C δ ε s : ℝ} {B : List A → Prop}

variable {τ : W A n → W A n} (h : Compatible (D.Encounter b s c C) τ)

include h

lemma flash_return {v : W A n} {u : W A b} {w : List A}
    (h₀ : D.flash b s c C τ v u w) : D.flash b s c C τ (τ v) u w := by
  obtain ⟨hv,he⟩ := h₀
  refine ⟨fun hn => hv (h.1.injective hn),?_⟩
  rw [h.1,D.impact_sym]
  exact he

lemma flash_edge (x : W A ℓ) (v : W A n) (u : W A b) (w : W A k)
    (ht : 0 < s-t) (hd : exp (t-s)*C ≤ δ)
    (hw : D.Crossing (s-t) (List.ofFn w))
    (h₀ : D.flash b s c C τ v u (List.ofFn w)) :
    D.pairEdge t c (D.outer b C) δ (arrange x v u w) (arrange x (τ v) u w) := by
  obtain ⟨hp,hl,ho,_⟩ := h.2 v h₀.1
  constructor
  · simp only [arrange,p_cat,hp]
  exact D.jump_past x (D.impact_jump u w ht hw hl h₀.2.1 h₀.2.2 ho hd)

theorem sensor_contract (hc : D.Covers M t c (D.outer b C) δ B)
    (ht : 0 < s-t) (hd : exp (t-s)*C ≤ δ) :
    D.Contract M (s-t) (D.floorMass b * D.flashes τ) B (D.flash b s c C τ) := by
  refine ⟨τ,maps_equiv _ _ ⟨τ,τ,h.1,h.1⟩ ?_,fun x w hm hw =>
    ⟨D.flashes_guard h w,fun v u h₀ => ⟨D.flash_return h h₀,?_⟩⟩⟩
  · intro x
    change (D.law n).p x = (D.law n).p (τ x)
    by_cases he : τ x = x
    · rw [he]
    exact (h.2 x he).1
  subst M
  have hu := D.flash_edge h x.get v u w.get ht hd (by simpa using hw) (by simpa using h₀)
  simpa only [arrange_eq,List.ofFn_get] using hc _ _ hu

end SIFS

end SimilarityDimension
