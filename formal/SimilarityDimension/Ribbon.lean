import SimilarityDimension.DenseSection
import SimilarityDimension.LargePieces

/-! Adding a uniformly chosen arc point supplies a fine coordinate transverse to the small-ball calculation. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω K : Type*} [Fintype Ω]

open Real
variable {Γ : Type*} [Fintype Γ] {μ : Law Ω} {ν : Law Γ}
    {X : Ω → E} {Y : Γ → E} {G : Γ → Prop} {R C s B A : ℝ}

variable {n : ℕ} {V : Submodule ℝ E} {H : Subgroup (Spin E)} {z : E}
    {s₀ d r : ℝ} {u : Fin n → E}

lemma narrow_fibres [Nonempty (Fin n)]
    (hs : ∀ i j, i ≠ j → 2*C < ‖u i-u j‖)
    (hi : ∀ i, ‖shadow V (u i-z)‖ ≤ R)
    (hn : Narrow ν (fun y => shadow V (Y y)) G (C+R) B) :
    Narrow (indep ν (uniform (Fin n))) (fun w => Y w.1 + u w.2)
      (fun w => G w.1) C (B*(n:ℝ)⁻¹) := by
  intro x
  let T (y : Γ) := G y ∧ ‖shadow V (Y y)-shadow V (x-z)‖ ≤ C+R
  rw [pct_prod]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hn (shadow V (x-z))) (by positivity : (0:ℝ) ≤ (n:ℝ)⁻¹))
  rw [pct,←mean_right]
  refine mean_mono ν fun y => ?_
  by_cases ht : T y
  · rw [show mark (G y ∧ _) = _ from mark_true ht,one_mul]
    refine uniform_sole fun i j hi' hj => ?_
    by_contra he
    have hh := (norm_sub_le_norm_sub_add_norm_sub _ x _).trans
      (add_le_add hi'.2 ((norm_sub_rev _ _).le.trans hj.2))
    rw [add_sub_add_left_eq_sub] at hh
    linarith [hs i j he]
  rw [show mark (G y ∧ _) = _ from mark_false ht,zero_mul]
  refine (pct_none _ fun i hh => ht ⟨hh.1,?_⟩).le
  rw [←map_sub,show Y y-(x-z)=(Y y+u i-x)-(u i-z) by abel,map_sub]
  exact (norm_sub_le _ _).trans (add_le_add ((shadow_bound _ _).trans hh.2) (hi i))

namespace ShortArc

variable (U : Spin E) (arc : ShortArc H z R (2*(C+R)) s n)

omit [FiniteDimensional ℝ E] in
lemma centered (i : Fin n) :
    ‖U (arc.g i z) - U z - U (arc.c i • arc.v)‖ ≤ s^2*R := by
  rw [←map_sub,←map_sub,U.norm_map,sub_sub]
  exact arc.near i

omit [FiniteDimensional ℝ E] in
lemma separated (i j : Fin n) (hi : i ≠ j) :
    2*(C*s^2) < ‖U (arc.g i z)-U (arc.g j z)‖ := by
  have h1 := norm_le_norm_sub_add
    (U (arc.c i • arc.v)-U (arc.c j • arc.v)) (U (arc.g i z)-U (arc.g j z))
  rw [norm_sub_rev _ (U (arc.g i z)-_),show U (arc.g i z)-U (arc.g j z) -
    (U (arc.c i • arc.v)-U (arc.c j • arc.v)) =
    (U (arc.g i z)-U z-U (arc.c i • arc.v))-(U (arc.g j z)-U z-U (arc.c j • arc.v)) by abel,
    ←map_sub,U.norm_map] at h1
  have h2 := (norm_sub_le _ _).trans (add_le_add (arc.centered U i) (arc.centered U j))
  linarith only [h1,h2,arc.spaced i j hi]

lemma projected (i : Fin n) :
    ‖shadow (line (U arc.v)) (U (arc.g i z)-U z)‖ ≤ s^2*R := by
  have he : shadow (line (U arc.v)) (U (arc.c i • arc.v)) = 0 :=
    (zero_shadow _).mpr (Submodule.mem_span_singleton.mpr ⟨arc.c i,(map_smul U _ _).symm⟩)
  simpa only [map_sub _ _ (U (_ • _)),he,sub_zero] using
    (shadow_bound (line (U arc.v)) _).trans (arc.centered U i)


omit [FiniteDimensional ℝ E] in
lemma width (hR : 0 ≤ R) (hs : 0 ≤ s) (h₁ : s ≤ 1) (i : Fin n) :
    ‖U (arc.g i z)-U z‖ ≤ 2*R*s := by
  have he := norm_le_norm_sub_add (U (arc.g i z)-U z) (U (arc.c i • arc.v))
  rw [U.norm_map (arc.c i • arc.v)] at he
  linarith only [he,arc.centered U i,arc.reach i,
    mul_le_mul_of_nonneg_right (show s^2 ≤ s by nlinarith) hR]

lemma positioned [Nonempty (Fin n)]
    (hn : Narrow ν (fun y => shadow (line (U arc.v)) (Y y)) G (C*s^2+s^2*R) B) :
    Narrow (indep ν (uniform (Fin n))) (fun w => Y w.1 + U (arc.g w.2 z))
      (fun w => G w.1) (C*s^2) (B*(n:ℝ)⁻¹) :=
  narrow_fibres (V:=line (U arc.v)) (C:=C*s^2) (R:=s^2*R) (z:=U z) (n:=n)
    (Y:=Y) (G:=G) (ν:=ν) (u:=fun i => U (arc.g i z)) (B:=B) (arc.separated U) (arc.projected U) hn

end ShortArc

end SimilarityDimension
