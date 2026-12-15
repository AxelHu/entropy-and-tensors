import WeakEmbeddings.Node
import AffineEmbeddings.Colors

/-! A finite set of probes distinguishes normalized cylinder maps. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

variable {F A : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : A → Sim F} {Y : Set F} {p q : Sim F} {s : ℝ}


lemma act_ext [Nontrivial F] (he : ∀ x, p.act x = q.act x) : p = q := by
  obtain ⟨u,v,h⟩ := exists_pair_ne F
  refine sim_ext (mul_right_cancel₀ (dist_ne_zero.mpr h) ?_) he
  rw [← p.dist_act,← q.dist_act,he,he]

/-- A basic pointwise neighborhood of the identity excluding unequal relative maps. -/
def WeakSeparation (ψ : A → Sim F) : Prop :=
  ∃ Z : Finset F, ∃ δ > (0:ℝ), ∀ u v : List A, word ψ u ≠ word ψ v →
    ∃ z ∈ Z, δ ≤ dist z ((word ψ u).back ((word ψ v).act z))

def CutProbes (ψ : A → Sim F) (Z : Finset F) (δ : ℝ) : Prop :=
  ∀ s, 0 < s → s < 1 → ∀ u v : List A, Cut ψ s u → Cut ψ s v →
    word ψ u ≠ word ψ v → ∃ z ∈ Z, δ ≤ dist z ((word ψ u).back ((word ψ v).act z))

def sampled (Z : Finset F) (s : ℝ) (x : F) (p : Sim F) : Z → F :=
  fun i => s⁻¹ • (p.act i - x)

lemma sampled_bound {Z : Finset F} {L : ℝ} {x y : F}
    (hs : 0 < s) (hp : p.r ≤ s) (hl : ∀ z ∈ Z, dist z y ≤ L)
    (hd : dist (p.act y) x ≤ s) (hL : 0 ≤ L) :
    sampled Z s x p ∈ Metric.closedBall (0 : Z → F) (L+1) := by
  rw [Metric.mem_closedBall,dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  intro i
  rw [sampled,norm_smul_of_nonneg (inv_pos.mpr hs).le,← dist_eq_norm,inv_mul_le_iff₀ hs,
    mul_add,mul_one]
  refine (dist_triangle _ (p.act y) _).trans (add_le_add ?_ hd)
  rw [p.dist_act]
  exact mul_le_mul hp (hl _ i.2) dist_nonneg hs.le

lemma sampled_detect {Z : Finset F} {δ b : ℝ} (x : F) (hs : 0 < s)
    (hp : b*s < p.r) (hδ : 0 < δ)
    (hd : dist (sampled Z s x p) (sampled Z s x q) ≤ b*δ)
    (hc : ∃ z ∈ Z, δ ≤ dist z (p.back (q.act z))) : False := by
  obtain ⟨z,hz,he⟩ := hc
  have he' := mul_le_mul_of_nonneg_left he p.pos.le
  rw [← p.dist_act,p.act_back] at he'
  have hi := (dist_le_pi_dist (sampled Z s x p) (sampled Z s x q) ⟨z,hz⟩).trans hd
  rw [sampled,sampled,dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,
    norm_smul_of_nonneg (inv_pos.mpr hs).le,← dist_eq_norm,inv_mul_le_iff₀ hs] at hi
  have h := mul_lt_mul_of_pos_right hp hδ
  rw [mul_comm b s,mul_assoc] at h
  exact h.not_ge (he'.trans hi)

end WeakEmbeddings
