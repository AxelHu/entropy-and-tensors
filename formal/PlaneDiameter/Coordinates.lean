import PlaneDiameter.DualError

/-! Transport an energy estimate across a common weighted interpolation of point positions. -/
noncomputable section
open Finset Set
namespace PlaneDiameter
set_option maxHeartbeats 1200000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

def Common (X : Set E) (Y : κ → Set E) (w : κ → ℝ) (r : ℝ) :=
  ∀ x ∈ X, ∃ f : κ → E, (∀ k, f k ∈ Y k) ∧ dist x (∑ k, w k • f k) ≤ r

lemma weighted_dist {w : κ → ℝ} (hw : Law w) (a b : κ → E) {x y : E} {r : ℝ}
    (hx : dist x (∑ k, w k • a k) ≤ r) (hy : dist y (∑ k, w k • b k) ≤ r) :
    dist x y ≤ avg w (fun k => dist (a k) (b k)) + 2*r := by
  have h : dist (∑ k, w k • a k) (∑ k, w k • b k) ≤
      avg w (fun k => dist (a k) (b k)) := by
    simp only [dist_eq_norm]
    simpa only [smul_sub, sum_sub_distrib] using hw.avg_scaled (f:=fun k => a k-b k)
  have h1 := dist_triangle x (∑ k, w k • a k) (∑ k, w k • b k)
  have h2 := dist_triangle_right x y (∑ k, w k • b k)
  linarith

omit [NormedSpace ℝ E] in
lemma pack_avg (p : ι → ℝ) (w : κ → ℝ) (f : ι → κ → E) :
    pair p (fun i j => avg w (fun k => dist (f i k) (f j k))) =
    avg w (fun k => pair p (dm (fun i => f i k))) := by
  simp only [avg,pair,dm,mul_sum]
  rw [sum_comm (γ:=κ)]
  simp_rw [sum_comm (γ:=κ)]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ =>
    sum_congr rfl (fun _ _ => by ring)))

theorem common_bound {X : Set E} {Y : κ → Set E} {w : κ → ℝ} {r : ℝ} {M : κ → ℝ}
    (hw : Law w) (h : Common X Y w r) (hY : ∀ k, Limit (Y k) (M k)) :
    Limit X (avg w M + 2*r) := by
  intro I _ p hp x hx
  choose f hf hg using (fun i => h (x i) (hx i))
  have hz := hp.charge (D:=dm x) (fun i j => weighted_dist hw (f i) (f j) (hg i) (hg j))
  rw [pack_avg] at hz
  exact hz.trans (add_le_add_left (sum_le_sum (fun k _ =>
    mul_le_mul_of_nonneg_left (hY k p hp (fun i => f i k) (fun i => hf i k)) (hw.pos k))) _)

lemma Limit.weaken {G : Type*} [Dist G] {X : Set G} {a b : ℝ} (h : Limit X a)
    (hab : a ≤ b) : Limit X b :=
  fun {_} [_] p hp x hx => (h p hp x hx).trans hab
