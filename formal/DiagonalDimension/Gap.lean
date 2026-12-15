import DiagonalDimension.Deficit

/-! Uniform quantitative gap in the absence of one-coordinate saturation. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I]

open Filter Topology

def Strict (S : Finset I) := ∀ j ∈ S, D.s S < D.s (S.erase j) + D.chi j

omit [Fintype I] in
lemma common_positive (S : Finset I) (f : I → ℝ) (hf : ∀ i ∈ S, 0 < f i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ S, δ < f i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert j S _ ih =>
    obtain ⟨δ,hδ,h⟩ := ih (fun i hi => hf _ (mem_insert_of_mem hi))
    have hj := hf j (mem_insert_self _ _)
    refine ⟨min δ (f j /2),lt_min hδ (by linarith),fun i hi => ?_⟩
    rcases mem_insert.mp hi with rfl|hi
    · exact (min_le_right _ _).trans_lt (by linarith)
    · exact (min_le_left _ _).trans_lt (h _ hi)

lemma gap (S : Finset I) (hs : D.Strict S) (r : ℝ) (hr : 0 ≤ r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j ∈ S, r * δ < D.s (S.erase j) + D.chi j - D.s S := by
  obtain ⟨δ,hδ,h⟩ := common_positive S (fun i => D.s (S.erase i) + D.chi i - D.s S)
    (fun i hi => sub_pos.mpr (hs i hi))
  refine ⟨δ / (r+1),by positivity,fun j hj => ?_⟩
  rw [←mul_div_assoc,div_lt_iff₀ (by positivity)]
  exact (show r*δ < δ*(r+1) by linarith).trans
    (mul_lt_mul_of_pos_right (h _ hj) (by positivity))

lemma block_gap (S : Finset I) {r δ : ℝ}
    (hgap : ∀ j ∈ S, r * δ < D.s (S.erase j) + D.chi j - D.s S) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ j ∈ S,
      r * (δ * n) + C < D.F (S.erase j) n + (n:ℝ) * D.chi j - D.F S n := by
  rw [eventually_all_finset]
  intro j hj
  have h := (((D.F_limit (S.erase j)).add_const (D.chi j)).sub (D.F_limit S)).sub
    (tendsto_const_div_atTop_nhds_zero_nat C)
  rw [sub_zero] at h
  filter_upwards [h.eventually_const_lt (hgap j hj),eventually_gt_atTop (0:ℕ)] with n hn hn'
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn'
  have ht := mul_lt_mul_of_pos_right hn hp
  simp only [sub_mul,add_mul,div_mul_cancel₀ _ hp.ne'] at ht
  linarith

lemma input_radius (B : Finset (List A)) (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : W A n, ∀ w : B, ∀ i, ∀ y : ℝ, |y| ≤ ε →
      |D.invR w.1 i * y / D.L x i| ≤ 1 := by
  let f (p : W A n × B × I) := |D.invR p.2.1.1 p.2.2 / D.L p.1 p.2.2| + 1
  obtain ⟨M,hm⟩ := (Set.finite_range f).bddAbove
  refine ⟨1 / (|M|+1),by positivity,fun x w i y hy => ?_⟩
  have he : |D.invR w.1 i / D.L x i| ≤ |M|+1 := by
    have h := hm (Set.mem_range_self (f:=f) (x,w,i))
    change f (x,w,i) ≤ M at h
    unfold f at h
    linarith [le_abs_self M]
  rw [←div_mul_eq_mul_div,abs_mul]
  exact (mul_le_mul he hy (abs_nonneg _) (by positivity)).trans_eq
    (mul_div_cancel₀ _ (by positivity))

end DIFS

end DiagonalDimension
