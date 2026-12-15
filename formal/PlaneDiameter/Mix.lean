import PlaneDiameter.Coordinates

/-! The two endpoints can instead be rounded independently, with different laws. -/
noncomputable section
open Finset Set
namespace PlaneDiameter
set_option maxHeartbeats 1200000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

def Blend (X Y : Set E) (κ : Type) [Fintype κ] (r : ℝ) :=
  ∀ x ∈ X, ∃ (q : κ → ℝ) (f : κ → E), Law q ∧ (∀ k, f k ∈ Y) ∧
    dist x (∑ k, q k • f k) ≤ r

lemma mixed_dist {w : κ → ℝ} {v : τ → ℝ} (hw : Law w) (hv : Law v) (a : κ → E)
    (b : τ → E) {x y : E} {r : ℝ}
    (hx : dist x (∑ k, w k • a k) ≤ r) (hy : dist y (∑ k, v k • b k) ≤ r) :
    dist x y ≤ avg w (fun k => avg v (fun l => dist (a k) (b l))) + 2*r := by
  have h := hw.mixture a (∑ k, v k • b k)
  have h0 : avg w (fun k => dist (a k) (∑ l, v l • b l)) ≤
      avg w (fun k => avg v (fun l => dist (a k) (b l))) := by
    apply sum_le_sum
    intro k _
    apply mul_le_mul_of_nonneg_left _ (hw.pos k)
    simpa only [dist_comm (a k)] using hv.mixture b (a k)
  have h1 := dist_triangle x (∑ k, w k • a k) (∑ k, v k • b k)
  have h2 := dist_triangle_right x y (∑ k, v k • b k)
  linarith

omit [NormedSpace ℝ E] in
lemma mixed_pair (p : ι → ℝ) (w : ι → κ → ℝ) (f : ι → κ → E) :
    pair p (fun i j => avg (w i) (fun k => avg (w j) (fun l => dist (f i k) (f j l)))) =
    pair (fun t : ι × κ => p t.1 * w t.1 t.2) (dm (fun t => f t.1 t.2)) := by
  simp only [Fintype.sum_prod_type,pair,avg,dm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ =>
    sum_congr rfl (fun _ _ => by ring)))

theorem blend_bound {X Y : Set E} {r M : ℝ}
    (h : Blend X Y κ r) (hY : Limit Y M) : Limit X (M + 2*r) := by
  intro I _ p hp x hx
  choose q f hq hf hg using (fun i => h (x i) (hx i))
  have hz := hp.charge (D:=dm x) (fun i j => mixed_dist (hq i) (hq j) (f i) (f j) (hg i) (hg j))
  rw [mixed_pair] at hz
  apply hz.trans
  apply add_le_add_left _ _
  refine hY _ ⟨fun t => mul_nonneg (hp.pos _) ((hq _).pos _),?_⟩ _ (fun t => hf t.1 t.2)
  rw [Fintype.sum_prod_type]
  simpa only [← mul_sum, (hq _).sum,mul_one] using hp.sum
