import SimilarityDimension.Glass

/-! A positive fraction of the square of every equal-scalar move is lost to a single conditioned block. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Metric MeasureTheory Real Filter Topology
variable {b : ℕ} {f : Spin E → ℝ} {B L δ : ℝ}

variable [FiniteDimensional ℝ E]


def drain (b : ℕ) (f : Spin E → ℝ) :=
  energy f - mean (D.law b) fun x => energy (D.glass x f)

lemma glass_decreases (hf : Continuous f) (x : W A b) :
    0 ≤ energy f-energy (D.glass x f) := by
  have hi := D.glass_gap hf x
  have ha := mean_nn (indep (post (D.law b) D.L x) (post (D.law b) D.L x))
    (fun p => energy_nn (D.pull p.1 f-D.pull p.2 f))
  linarith only [hi,ha]

lemma drain_nn (hf : Continuous f) (b : ℕ) : 0 ≤ D.drain b f := by
  simpa only [mean_sub,mean_const,drain] using mean_nn (D.law b) (D.glass_decreases hf)

lemma drain_move (hf : Continuous f) {u : Spin E} (hu : u ∈ D.moves b) :
    energy (wave f u) ≤ 2*D.drain b f / D.floorMass b ^ 3 := by
  obtain ⟨x,y,he,rfl⟩ := hu
  let q := post (D.law b) D.L x
  have h := mean_at (indep q q) (fun p => energy (D.pull p.1 f-D.pull p.2 f))
    (fun _ => energy_nn _) (x,y)
  rw [D.glass_gap hf,D.pair_wave] at h
  have h0 := D.floor_pos b
  have h1 : D.floorMass b * D.floorMass b ≤ (indep q q).p (x,y) :=
    mul_le_mul (D.floor_post _ _ rfl) (D.floor_post _ _ he) h0.le (q.nn _)
  have h2 := (mul_le_mul_of_nonneg_right h1 (energy_nn _)).trans h
  have h3 := mean_at (D.law b) _ (D.glass_decreases hf) x
  rw [mean_sub,mean_const] at h3
  have h4 := (mul_le_mul_of_nonneg_right (D.floor_le x) (D.glass_decreases hf x)).trans h3
  rw [le_div_iff₀ (by positivity)]
  unfold drain
  linarith only [mul_le_mul_of_nonneg_left h2 h0.le,h4]

def penalty (b : ℕ) := 4 / D.floorMass b^3

omit [FiniteDimensional ℝ E] in
lemma penalty_pos (b : ℕ) : 0 < D.penalty b := by
  have := D.floor_pos b
  unfold penalty;positivity

theorem drain_energy {H : Subgroup (Spin E)} [CompactSpace H]
    (hc : Centered D.K H f) (hn : Net H (D.moves b) B δ)
    (hb : 0 ≤ B) (hd : 0 ≤ δ) (hl : StepLip L f) (hL : 0 ≤ L) :
    energy f ≤ D.penalty b * B^2 * D.drain b f + 2*(L*δ)^2 := by
  have hi := D.floor_pos b
  have hj := D.drain_nn hl.cont b
  refine (hc.net hn hb hd hl hL (by positivity : 0 ≤ 2*D.drain b f / D.floorMass b ^ 3)
    (fun _ hu => D.drain_move hl.cont hu)).trans_eq ?_
  unfold penalty
  ring

end SIFS

end SimilarityDimension
