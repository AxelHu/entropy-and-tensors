import WeakEmbeddings.Desk
import AffineEmbeddings.Colors

/-! Compact covers of the inverse isometries and the whole state region. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

namespace World
variable {m : World E F A} {n W T B i j k d l H : ℕ} {θ ρ : ℝ}

open AffineEmbeddings.Model (Turns)
structure Palette (δ : ℝ) where
  paint : Sim F → (F →L[ℝ] F)
  colors : Finset (F →L[ℝ] F)
  mem : ∀ u, paint u ∈ colors
  matchU : ∀ {u v}, paint u = paint v → Turns u v δ

lemma palette [FiniteDimensional ℝ F] {δ : ℝ} (hd : 0 < δ) :
    Nonempty (Palette (F:=F) δ) := by
  obtain ⟨c,C,hc,h⟩ := coloring (isCompact_closedBall (0 : F →L[ℝ] F) 1) hd
  have hm (u : Sim F) : invLin u ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
    intro x
    rw [invLin_apply,LinearIsometryEquiv.norm_map,one_mul]
  refine ⟨⟨fun u => c (invLin u), C, fun u => hc _ (hm u),?_⟩⟩
  intro u v he x
  have hb := h _ (hm u) _ (hm v) he
  rw [dist_eq_norm] at hb ⊢
  exact ((invLin u-invLin v).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg x))


lemma state_grid (m : World E F A) [FiniteDimensional ℝ F] {δ : ℝ} (hd : 0 < δ) :
    ∃ c : Emb E F → Emb E F, ∃ C : Finset (Emb E F),
      (∀ x ∈ m.admissible, c x ∈ C) ∧
      ∀ x ∈ m.admissible, ∀ y ∈ m.admissible, c x = c y → m.Near x y δ := by
  obtain ⟨B,hb,hB⟩ := m.src.cp.isBounded.exists_pos_norm_le
  have hp : 0 < 1 + B := by positivity
  obtain ⟨c,C,hm,hh⟩ := coloring m.compact_admissible (div_pos hd hp)
  refine ⟨c,C,hm,?_⟩
  intro x hx y hy he z hz
  have h := hh x hx y hy he
  rw [Prod.dist_eq,max_le_iff] at h
  have h₁ := h.1
  rw [dist_eq_norm] at h₁
  refine (dist_add_add_le _ _ _ _).trans ((add_le_add h.2 ?_).trans
    (show δ / (1+B) + δ / (1+B) * B ≤ δ by field_simp; nlinarith))
  rw [dist_eq_norm]
  exact ((x.1-y.1).le_opNorm z).trans (mul_le_mul h₁ (hB z hz)
    (norm_nonneg z) (div_pos hd hp).le)

end World
end WeakEmbeddings
