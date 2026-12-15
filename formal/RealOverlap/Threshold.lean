import RealOverlap.Weights

/-! Pointwise bound for the cost of revealing one threshold of an independent sum. -/
noncomputable section
namespace RealOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
variable {A B : Type*} [Fintype A] [Fintype B]
  (μ : Law A) (ν : Law B) (X : A → ℝ) (Y : B → ℝ)

def productLaw : Law (A × B) where
  p z := μ.p z.1 * ν.p z.2
  nn z := mul_nonneg (μ.nn _) (ν.nn _)
  total := by rw [Fintype.sum_prod_type]; simp only [← mul_sum, μ.total, ν.total, mul_one]

def sumKey (z : A × B) := X z.1 + Y z.2
def cut (a : ℝ) (z : A × B) := decide (X z.1 ≤ a)

def testCost (a : ℝ) :=
  (productLaw μ ν).H (finer (sumKey X Y) (cut X (B:=B) a)) -
    (productLaw μ ν).H (sumKey X Y)

def predict (a s : ℝ) (b : Bool) :=
  vote (cdf μ X true a) (cdf ν (fun y => -Y y) true (a-s)) b

/-- The two orientations of the predictor use ≤ and <, respectively. -/
def contrast (b : Bool) (z : A × B) (u : ℝ) :=
  2 * profile μ X b z.1 u * profile ν Y b z.2 u

lemma contrast_nn (b : Bool) (z : A × B) (u : ℝ) : 0 ≤ contrast μ ν X Y b z u :=
  mul_nonneg (mul_nonneg zero_le_two (profile_nn _ _ _ _ _)) (profile_nn _ _ _ _ _)

private lemma at_cut (a : ℝ) (z : A × B) (hz : 0 < (productLaw μ ν).p z) :
    0 < predict μ ν X Y a (sumKey X Y z) (cut X a z) ∧
    -Real.log (predict μ ν X Y a (sumKey X Y z) (cut X a z)) ≤
      contrast μ ν X (fun y => -Y y) true z (a-X z.1)
        + contrast μ ν (fun x => -X x) Y false z (X z.1-a) := by
  rcases z with ⟨x,y⟩
  change 0 < μ.p x * ν.p y at hz
  have hx : 0 < μ.p x := pos_of_mul_pos_left hz (ν.nn y)
  have hy : 0 < ν.p y := pos_of_mul_pos_right hz (μ.nn x)
  simp only [predict, cut, sumKey, vote, decide_eq_true_eq]
  by_cases h : X x ≤ a
  · rw [if_pos h]
    have hp := hx.trans_le (cdf_ge μ X true a x (by simpa using h))
    have hq := hy.trans_le (cdf_ge ν (fun y => -Y y) true (a-(X x+Y y)) y
      (by simp; linarith))
    refine ⟨hit_pos hp hq (cdf_le ..) (cdf_le ..), ?_⟩
    apply le_add_of_le_of_nonneg _ (contrast_nn ..)
    have hu : before true 0 (a-X x) := by simp; linarith
    simp only [contrast, profile, if_pos hu,
      show X x + (a - X x) = a by ring, show -Y y + (a - X x) = a-(X x+Y y) by ring]
    exact hit_loss hp hq (cdf_le ..) (cdf_le ..)
  · rw [if_neg h, ← cdf_reflect, ← cdf_reflect]
    simp only [Bool.not_true, neg_neg]
    have hp := hx.trans_le (cdf_ge μ (fun x => -X x) false (-a) x
      (by simp; linarith))
    have hq := hy.trans_le (cdf_ge ν Y false (-(a-(X x+Y y))) y
      (by simp; linarith))
    refine ⟨hit_pos hp hq (cdf_le ..) (cdf_le ..), ?_⟩
    apply le_add_of_nonneg_of_le (contrast_nn ..)
    have hu : before false 0 (X x-a) := by simp; linarith
    simp only [contrast, profile, if_pos hu,
      show -X x + (X x-a) = -a by ring, show Y y + (X x-a) = -(a-(X x+Y y)) by ring]
    exact hit_loss hp hq (cdf_le ..) (cdf_le ..)

theorem cut_bound (a : ℝ) : testCost μ ν X Y a ≤
    ∑ z, (productLaw μ ν).p z * (contrast μ ν X (fun y => -Y y) true z (a-X z.1)
        + contrast μ ν (fun x => -X x) Y false z (X z.1-a)) := by
  refine le_trans (forecast (productLaw μ ν) (sumKey X Y) (cut X a) (predict μ ν X Y a)
    (fun _ b => vote_nn (cdf_nn ..) (cdf_nn ..) (cdf_le ..) (cdf_le ..) b)
    (fun _ => vote_sum ..) (fun z hz => (at_cut μ ν X Y a z hz).1)) ?_
  refine sum_le_sum fun z _ => ?_
  rcases ((productLaw μ ν).nn z).eq_or_lt with h|h
  · simp [← h]
  · exact mul_le_mul_of_nonneg_left (at_cut μ ν X Y a z h).2 h.le

end RealOverlap
