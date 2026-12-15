import AffineEmbeddings.Probe

/-! Finite rotation and state labels. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

lemma coloring {Z : Type*} [PseudoMetricSpace Z] {D : Set Z} (h : IsCompact D)
    {ε : ℝ} (he : 0 < ε) :
    ∃ c : Z → Z, ∃ C : Finset Z, (∀ x ∈ D, c x ∈ C) ∧
      ∀ x ∈ D, ∀ y ∈ D, c x = c y → dist x y ≤ ε := by
  obtain ⟨T,_,hT,ht⟩ := h.finite_cover_balls (half_pos he)
  have hs (x : Z) (hx : x ∈ D) : ∃ y ∈ T, dist x y < ε/2 := by
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (ht hx)
    obtain ⟨hy,hxy⟩ := Set.mem_iUnion.mp hy
    exact ⟨y,hy,Metric.mem_ball.mp hxy⟩
  let c := fun x => if h : x ∈ D then (hs x h).choose else x
  have hc (x : Z) (hx : x ∈ D) : c x ∈ T ∧ dist x (c x) < ε/2 := by
    unfold c
    rw [dif_pos hx]
    exact (hs x hx).choose_spec
  refine ⟨c,hT.toFinset,fun x hx => hT.mem_toFinset.mpr (hc x hx).1,?_⟩
  intro x hx y hy heq
  have h₁ := (hc x hx).2
  have h₂ := (hc y hy).2
  rw [heq] at h₁
  exact (dist_triangle_right _ _ (c y)).trans (by linarith only [h₁,h₂])

namespace Model
variable (m : Model E F A)

def Turns (p q : Sim F) (δ : ℝ) : Prop :=
  ∀ x : F, dist (p.U.symm x) (q.U.symm x) ≤ δ * ‖x‖

structure Palette (δ : ℝ) where
  paint : List A → (F →L[ℝ] F)
  colors : Finset (F →L[ℝ] F)
  mem : ∀ u, paint u ∈ colors
  matchU : ∀ {u v}, paint u = paint v → Turns (word m.ψ u) (word m.ψ v) δ

lemma palette [FiniteDimensional ℝ F] {δ : ℝ} (hd : 0 < δ) :
    Nonempty (m.Palette δ) := by
  obtain ⟨c,C,hc,h⟩ := coloring (isCompact_closedBall (0 : F →L[ℝ] F) 1) hd
  have hm (u) : invLin (word m.ψ u) ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
    intro x
    rw [invLin_apply,LinearIsometryEquiv.norm_map,one_mul]
  refine ⟨⟨fun u => c (invLin (word m.ψ u)), C, fun u => hc _ (hm u),?_⟩⟩
  intro u v he x
  have hb := h _ (hm u) _ (hm v) he
  rw [dist_eq_norm] at hb ⊢
  exact ((invLin (word m.ψ u)-invLin (word m.ψ v)).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg x))


lemma state_grid [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {δ : ℝ} (hd : 0 < δ) :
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

end Model
end AffineEmbeddings
