import SimilarityDimension.March

/-! A displacement chain meets few pairs of coarse and transverse cells. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Module Real
variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (X : Ω → E) (z : E) (M : ℕ)

omit [FiniteDimensional ℝ E] in
lemma drift_bound {x u : Ω} {j : ℕ} (hj : j < M) (h : pathAt X z M j x u) :
    ‖(M:ℝ)⁻¹ • X u - (M:ℝ)⁻¹ • X x‖ ≤ 1 + ‖z‖ := by
  have hp : 0 < M := Nat.zero_lt_of_lt hj
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    inv_mul_le_iff₀ (by positivity),mul_add,mul_one]
  have hh := norm_add_le (X u - X x - (j:ℝ) • z) ((j:ℝ) • z)
  rw [sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg j)] at hh
  exact hh.trans (add_le_add ((path_bound X z M hj h).trans
    (by exact_mod_cast Nat.succ_le_of_lt hp)) (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hj.le) (norm_nonneg _)))

lemma transverse_bound {x u : Ω} {j : ℕ} (hj : j < M) (h : pathAt X z M j x u) :
    ‖shadow (line z) (X u) - shadow (line z) (X x)‖ ≤ 1 := by
  have hh := (shadow_bound (line z) _).trans (path_bound X z M hj h)
  have hz : shadow (line z) z = 0 :=
    (zero_shadow _).mpr (Submodule.mem_span_singleton_self z)
  simpa only [map_sub,map_smul,hz,smul_zero,sub_zero] using hh

def crossCap (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : ℝ) :=
  (2*(1+C)+3) ^ finrank ℝ E * (2*(1:ℝ)+3) ^ finrank ℝ E

lemma tower_box {C : ℝ} (hC : ‖z‖ ≤ C) (x : Ω) :
    ∃ b : Finset (Label E × Label E), (b.card:ℝ) ≤ crossCap E C ∧
      ∀ j ∈ range M, ∀ y, tower X z M j x y → view z M (X y) ∈ b := by
  have hc := (norm_nonneg _).trans hC
  obtain ⟨a,ha,he⟩ := near_box ((M:ℝ)⁻¹ • X x) (R:=1+C) (by positivity)
  obtain ⟨b,hb,hf⟩ := near_box (shadow (line z) (X x)) zero_le_one
  refine ⟨a ×ˢ b,?_,?_⟩
  · rw [card_product,Nat.cast_mul]
    exact mul_le_mul ha hb (Nat.cast_nonneg _) (by positivity)
  · rintro j hj y ⟨u,h,hy,_⟩
    rw [←hy]
    exact mem_product.mpr ⟨he _ ((drift_bound X z M (mem_range.mp hj) h).trans
      (add_le_add le_rfl hC)),hf _ (transverse_bound X z M (mem_range.mp hj) h)⟩

end SimilarityDimension
