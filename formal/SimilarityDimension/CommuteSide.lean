import SimilarityDimension.Silent
import SimilarityDimension.Walk

/-! Short elements of the generating group commute on the common kernel of the derived tangent algebra. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module Filter Topology Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {K : Subgroup (Spin E)} {X Y : Op E} {t : ℝ}

variable {H : Subgroup (Spin E)} {r : ℝ}


namespace Hub
variable (U : Hub K)

theorem commute_side :
    ∃ a : ℝ, 0 < a ∧ ∀ g ∈ K, ‖depart g‖ ≤ a → ∀ h ∈ K, ‖depart h‖ ≤ a →
      ∀ z ∈ silent U.H, g (h z) = h (g z) := by
  obtain ⟨s,hs,hf⟩ := small_silence U.h_closed
  refine ⟨min U.r (s/4),lt_min U.pos (by positivity),fun g hg ha h hh hb z hz => ?_⟩
  rw [le_min_iff] at ha hb
  have he := derived_pair (patch_in hg ha.1) (patch_in hh hb.1)
  have hd : ‖depart (g*h*g⁻¹*h⁻¹)‖ ≤ s := by
    have hi (v : Spin E) : ‖depart v⁻¹‖ = ‖depart v‖ := by
      simpa only [depart_norm,inv_one] using spin_dist_inv v 1
    linarith only [depart_bound (g*h*g⁻¹) h⁻¹,depart_bound (g*h) g⁻¹,depart_bound g h,
      hi g,hi h,ha.2,hb.2]
  have ht := hf _ he hd _ (U.h_normal.silent_map (K.mul_mem hh hg) hz)
  change ((g*h*g⁻¹*h⁻¹)*(h*g)) z = (h*g) z at ht
  rw [show g*h*g⁻¹*h⁻¹*(h*g)=g*h by group] at ht
  exact ht

variable {T : Type*} (f : T → Spin E)

omit [FiniteDimensional ℝ E] in
lemma side_perm (hk : ∀ a, f a ∈ K)
    (hc : ∀ a b, ∀ z ∈ silent U.H, f a (f b z) = f b (f a z))
    {x y : List T} (hp : List.Perm x y) (z : E) (hz : z ∈ silent U.H) :
    (x.map f).prod z = (y.map f).prod z := by
  induction hp with
  | nil => rfl
  | cons a _ ih => simp only [List.map_cons,List.prod_cons,SIFS.mul_apply,ih]
  | swap a b l =>
    have hi : (l.map f).prod ∈ K := by
      induction l with
      | nil => simp
      | cons u l ih => simpa only [List.map_cons,List.prod_cons] using K.mul_mem (hk u) ih
    exact hc b a _ (U.h_normal.silent_map hi hz)
  | trans _ _ ih ih' => exact ih.trans ih'

end Hub

end SimilarityDimension
