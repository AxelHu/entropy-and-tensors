import DiagonalDimension.Frequency

/-! Concentration bound on every single rectangular observation cell. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {I : Type*} [Fintype I] (q : I → ℕ)

variable {Ω : Type*} [Fintype Ω] (μ : Law Ω) (X : Ω → I → ℝ)

def Decay (c : ℝ) :=
  ∀ m n : Freq q, ‖osc μ (fun x => test q (delta q m n) (X x))‖ ≤
    Real.exp (-c * ∑ i, delta q m n i ^ 2)

variable {c : ℝ}

lemma kernel_estimate (hc : 0 < c) (h : Decay q μ X c) (y : I → ℝ) :
    mean μ (fun x => kernel q (X x - y)) ≤ (Fintype.card (Freq q):ℝ) *
      (2 * geom c) ^ Fintype.card I := by
  simp_rw [kernel_eq]
  rw [mean_sum]
  refine le_trans (b:=∑ _ : Freq q, (2 * geom c) ^ Fintype.card I)
    (sum_le_sum fun m _ => ?_) (by simp)
  rw [mean_sum]
  refine le_trans (sum_le_sum fun n _ => ?_) (rectangle q hc m)
  simp_rw [←test_sub,sub_eq_add_neg]
  exact (mean_cos_le μ (fun x => test q (delta q m n) (X x))
    (-test q (delta q m n) y)).trans (h m n)

lemma card_freq : (Fintype.card (Freq q):ℝ) = ∏ i, (q i:ℝ) := by
  simp [Freq,Fintype.card_pi]

theorem small_ball (hq : ∀ i, 0 < q i) (hc : 0 < c) (h : Decay q μ X c) (z : Ω) :
    prob μ (tags X) (tags X z) ≤ (4 * (2 * geom c) ^ Fintype.card I) /
      Fintype.card (Freq q) := by
  let Q := (Fintype.card (Freq q):ℝ)
  have hp : 0 < Q := by
    unfold Q
    rw [card_freq]
    exact prod_pos fun i _ => Nat.cast_pos.mpr (hq i)
  have hk : prob μ (tags X) (tags X z) * (Q/2)^2 ≤
      mean μ (fun x => kernel q (X x - X z)) := by
    rw [←indicator,←mean_right]
    refine mean_mono μ fun x => ?_
    split
    · rename_i hx
      rw [one_mul]
      exact kernel_high q hq (fun i => same_cell (congrFun hx i))
    · rw [zero_mul]
      exact sq_nonneg _
  have hg := hk.trans (kernel_estimate q μ X hc h (X z))
  rw [le_div_iff₀ hp]
  refine le_of_mul_le_mul_right ?_ hp
  unfold Q at *
  linarith

theorem kernel_entropy (hq : ∀ i, 0 < q i) (hc : 0 < c) (h : Decay q μ X c) :
    (∑ i, Real.log (q i:ℝ)) - Real.log (4 * (2 * geom c) ^ Fintype.card I) ≤
    gridH μ X := by
  have hg := geom_pos hc
  rw [gridH,H_mean,←mean_const μ ((∑ i, Real.log (q i:ℝ)) - _)]
  refine mean_le μ fun x hx => ?_
  have hh := Real.log_le_log (prob_pos μ (tags X) hx) (small_ball q μ X hq hc h x)
  rw [card_freq,Real.log_div (by positivity) (prod_pos fun i _ =>
    Nat.cast_pos.mpr (hq i)).ne',Real.log_prod (fun i _ => (Nat.cast_pos.mpr (hq i)).ne')] at hh
  linarith

end DiagonalDimension
