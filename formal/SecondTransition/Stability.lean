import SecondTransition.RowLoss

noncomputable section
namespace SecondTransition
open FactorialThreshold Finset
open scoped Classical

variable {w x e d p u B b β δ : ℝ} {h : ℕ}

lemma interval_sq (hw : 0 ≤ w) (hw' : w ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (w-x)^2 ≤ 1 := by
  linarith only [mul_nonneg (show 0 ≤ 1+(w-x) by linarith) (show 0 ≤ 1-(w-x) by linarith)]

namespace Profile

variable {I : Finset ℕ} (P : Profile I) {i j : ℕ} {R z : ℝ}

def gap (h : ℕ) (z : ℝ) := profit h P.time z - P.revenue h

def pointGap (h : ℕ) (z : ℝ) (j i : ℕ) :=
  P.gap h z + P.time*P.slack 1 h (P.yieldAt 1 h j) j i

def reuseLoss (z : ℝ) (i : ℕ) := P.e i*((1-P.balance i)+(P.w i-z)^2)

def freshLoss (z : ℝ) (i : ℕ) := P.d i*(P.w i-z)^2

def widthLoss (i : ℕ) := P.x i-P.w i

def displaced (z : ℝ) (i : ℕ) := (P.w i-z)^2

def optimal (h j : ℕ) := ∀ i ∈ I, P.yieldAt 1 h i ≤ P.yieldAt 1 h j

lemma gap_nonneg (hh : 2 ≤ h) (T : Peak h P.time z) : 0 ≤ P.gap h z :=
  sub_nonneg.mpr (P.peak_bound hh T)

lemma sandwich (hi : i ∈ I) (hj : j ∈ I) (ht : P.optimal h j) :
    0 ≤ P.slack 1 h (P.yieldAt 1 h j) j i :=
  P.slack_nonneg zero_le_one hi hj (ht i hi) le_rfl

lemma bounded (hi : i ∈ I) :
    P.d i ≤ 1 ∧ P.e i ≤ 1 ∧ P.widthLoss i ≤ 1 := by
  unfold widthLoss
  exact ⟨by linarith [P.budget hi,P.w0 i hi,P.e0 i hi],
    by linarith [P.budget hi,P.w0 i hi,P.d0 i hi],
    by linarith [P.w0 i hi,P.x1 hi]⟩

lemma subloss (hh : 2 ≤ h) (hi : i ∈ I) (hj : j ∈ I) (ht : P.optimal h j) :
    P.yieldAt 1 h j*P.widthLoss i ≤ P.slack 1 h (P.yieldAt 1 h j) j i ∧
    P.e i*(P.yieldAt 1 h j-P.yieldAt 1 h i) ≤ P.slack 1 h (P.yieldAt 1 h j) j i ∧
    P.newLoss (P.yieldAt 1 h j) j i ≤ P.slack 1 h (P.yieldAt 1 h j) j i := by
  have hr := P.rent_nonneg 1 h hj
  have ha := P.row_loss (show 0 < h by omega) hi hj ht
  have h₁ := mul_nonneg hr (sub_nonneg.mpr (P.wx i hi))
  have h₂ := mul_nonneg (P.e0 i hi) (sub_nonneg.mpr (ht i hi))
  have h₃ := P.newLoss_nonneg hr hi hj
  unfold widthLoss
  exact ⟨by linarith only [ha,h₂,h₃],by linarith only [ha,h₁,h₃],by linarith only [ha,h₁,h₂]⟩

lemma width_loss (hh : 2 ≤ h) (T : Peak h P.time z)
    (hi : i ∈ I) (hj : j ∈ I) (ht : P.optimal h j) :
    profit h P.time z*P.widthLoss i ≤ P.pointGap h z j i := by
  have h1 := mul_le_mul_of_nonneg_right (P.revenue_le ht)
    (show 0 ≤ P.widthLoss i from sub_nonneg.mpr (P.wx i hi))
  have h2 := mul_le_of_le_one_right (P.gap_nonneg hh T) (P.bounded hi).2.2
  have h3 := mul_le_mul_of_nonneg_left (P.subloss hh hi hj ht).1 P.time_nonneg
  unfold pointGap gap at *
  linarith only [h1,h2,h3]

lemma reuse_loss (hh : 2 ≤ h) (T : Peak h P.time z)
    (hi : i ∈ I) (hj : j ∈ I) (ht : P.optimal h j) :
    profit h P.time z*P.reuseLoss z i ≤ 3*P.pointGap h z j i := by
  have h1 := mul_le_mul_of_nonneg_left (P.anchor_loss hh T hi ht) (P.e0 i hi)
  have h2 := mul_le_of_le_one_right (P.gap_nonneg hh T) (P.bounded hi).2.1
  have h3 := mul_le_mul_of_nonneg_left (P.subloss hh hi hj ht).2.1 P.time_nonneg
  unfold reuseLoss
  unfold pointGap gap at *
  linarith only [h1,h2,h3]

end Profile


end SecondTransition
end
