import SimilarityOverlap.Tree

/-! Branch probabilities and deterministic surprise on finite observation trees. -/
noncomputable section
namespace SimilarityOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
namespace Tree
variable {Ω K Z : Type*} [Fintype Ω] (T : Tree Ω K)

def share (i j : ℕ) (x : Ω) : ℝ := prob (T.cond i x) (T.key j) (T.key j x)
def q (i : ℕ) (x : Ω) : ℝ := T.share i (i+1) x
def cost (i : ℕ) (x : Ω) : ℝ := 1 - T.q i x
def J (i : ℕ) (x : Ω) : ℝ := -Real.log (T.q i x)

lemma share_pos (i j : ℕ) (x : Ω) : 0 < T.share i j x :=
  prob_pos _ _ (T.supp.mpr rfl)
lemma share_cap (i j : ℕ) (x : Ω) : T.share i j x ≤ 1 := m_cap _ _
lemma q_pos (i : ℕ) (x : Ω) : 0 < T.q i x := T.share_pos _ _ _
lemma q_cap (i : ℕ) (x : Ω) : T.q i x ≤ 1 := T.share_cap _ _ _
lemma cost_nn (i : ℕ) (x : Ω) : 0 ≤ T.cost i x := sub_nonneg.mpr (T.q_cap i x)
lemma cost_cap (i : ℕ) (x : Ω) : T.cost i x ≤ 1 := sub_le_self _ (T.q_pos i x).le
lemma J_nn (i : ℕ) (x : Ω) : 0 ≤ T.J i x :=
  neg_nonneg.mpr (Real.log_nonpos (T.q_pos i x).le (T.q_cap i x))

lemma share_eq {i j : ℕ} (h : i ≤ j) {x y : Ω} (e : T.key j x = T.key j y) :
    T.share i j x = T.share i j y := by
  rw [share,share,T.stable (T.refines i j h x y e),e]

lemma q_eq {i : ℕ} {x y : Ω} (e : T.key (i+1) x = T.key (i+1) y) :
    T.q i x = T.q i y := T.share_eq (Nat.le_succ i) e

lemma J_eq {i : ℕ} {x y : Ω} (e : T.key (i+1) x = T.key (i+1) y) :
    T.J i x = T.J i y := by rw [J,J,T.q_eq e]

lemma share_ratio {i j : ℕ} (h : i ≤ j) (x : Ω) :
    T.share i j x = prob T.μ (T.key j) (T.key j x) / prob T.μ (T.key i) (T.key i x) := by
  unfold share cond
  rw [post_prob _ _ _ (T.pos x)]
  have he : cell (finer (T.key i) (T.key j)) x = cell (T.key j) x := by
    ext y
    simp [finer, and_iff_right_of_imp (T.refines i j h y x)]
  rw [prob_cell, he]
  rfl

lemma share_log {i j : ℕ} (h : i ≤ j) (x : Ω) :
    -Real.log (T.share i j x) =
    -Real.log (prob T.μ (T.key j) (T.key j x)) - -Real.log (prob T.μ (T.key i) (T.key i x)) := by
  rw [T.share_ratio h,Real.log_div (prob_pos _ _ (T.pos x)).ne' (prob_pos _ _ (T.pos x)).ne']
  ring

lemma surprise {i j : ℕ} (h : i ≤ j) (x : Ω) :
    ∑ r ∈ Ico i j, T.J r x = -Real.log (T.share i j x) := by
  induction j, h using Nat.le_induction with
  | base => simp [T.share_log le_rfl]
  | succ j h ih =>
    rw [sum_Ico_succ_top h, ih, J, q, T.share_log h, T.share_log (Nat.le_succ _),
      T.share_log (h.trans (Nat.le_succ _))]
    ring

lemma mean_J (i : ℕ) : mean T.μ (T.J i) = T.μ.H (T.key (i+1)) - T.μ.H (T.key i) := by
  rw [H_mean,H_mean,←mean_sub]
  exact mean_eq _ fun x _ => T.share_log (Nat.le_succ i) x

lemma share_avg {i j : ℕ} (h : i ≤ j) (x : Ω) (f : Ω → ℝ) :
    T.avg i x (fun y => bit (T.key j y = T.key j x) * f y) =
      T.share i j x * T.avg j x f := by
  rw [←T.tower h]
  have he : ∀ y, T.avg j y (fun z => bit (T.key j z = T.key j x) * f z) =
      bit (T.key j y = T.key j x) * T.avg j x f := by
    intro y
    by_cases hy : T.key j y = T.key j x
    · unfold avg
      rw [T.stable hy, bit_yes hy,one_mul]
      exact T.avg_eq _ _ fun z hz => by rw [bit_yes hz,one_mul]
    rw [bit_no hy,zero_mul]
    exact T.avg_const _ _ fun z hz => by rw [bit_no (show T.key j z ≠ T.key j x from
      fun hq => hy (hz.symm.trans hq)), zero_mul]
  simp_rw [he]
  simp only [avg, mean_right, bit, indicator, share]

lemma avg_pull {i j : ℕ} (h : i ≤ j) (x : Ω) (f g : Ω → ℝ)
    (hf : ∀ y z, T.key j y = T.key j z → f y = f z) :
    T.avg i x (fun y => f y * g y) = T.avg i x (fun y => f y * T.avg j y g) := by
  rw [←T.tower h]
  exact T.avg_eq _ _ fun y _ =>
    (T.avg_eq j y (g := fun z => f y * g z) fun z hz => by rw [hf z y hz]).trans
      (mean_left _ _ _)

end Tree

end SimilarityOverlap
