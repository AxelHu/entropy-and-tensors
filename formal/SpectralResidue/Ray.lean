import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Limits on primitive rays, from the joint convexity theorem for placed tensors. -/
namespace SpectralResidue
open Filter Topology

/-- Fix a primitive coefficient array and a placement. The function is the
scale-one value when the placement is dilated by the argument. -/
structure Ray where
  f : ℝ → ℝ
  nonneg : ∀ t, 0 ≤ t → 0 ≤ f t
  zero : f 0 = 0
  convex : ConvexOn ℝ (Set.Ici 0) f
  bound : ∃ B, ∀ t, 0 < t → f t ≤ B * t

namespace Ray
variable (R : Ray)

noncomputable def price (s : ℝ) := s * R.f (1/s)

lemma price_nonneg (s : ℝ) (hs : 0 < s) : 0 ≤ R.price s :=
  mul_nonneg hs.le (R.nonneg _ (by positivity))

theorem antitone {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : R.price t ≤ R.price s := by
  have ht := hs.trans_le hst
  have h := R.convex.2 (Set.mem_Ici.mpr (by positivity : (0:ℝ) ≤ 1/s))
    (Set.mem_Ici.mpr (le_rfl : (0:ℝ) ≤ 0)) (by positivity : 0 ≤ s/t) (sub_nonneg.mpr <| (div_le_one ht).mpr hst) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, R.zero] at h
  rw [show s/t * (1/s) = 1/t by field_simp] at h
  unfold price
  calc
    _ ≤ t * (s/t * R.f (1/s)) := mul_le_mul_of_nonneg_left h ht.le
    _ = _ := by field_simp

noncomputable def residue := ⨅ s : ℝ, R.price (max s 1)
noncomputable def generic := ⨆ s : ℝ, R.price (1 / max s 1)

lemma below : BddBelow (Set.range fun s ↦ R.price (max s 1)) := by
  exact ⟨0, by rintro _ ⟨x,rfl⟩; exact R.price_nonneg _ (by positivity)⟩

lemma above : BddAbove (Set.range fun s ↦ R.price (1 / max s 1)) := by
  obtain ⟨b,hb⟩ := R.bound
  refine ⟨b, ?_⟩
  rintro _ ⟨x,rfl⟩
  let s := 1 / max x 1
  have hs : 0 < s := by unfold s; positivity
  calc
    R.price s ≤ s * (b * (1/s)) := mul_le_mul_of_nonneg_left (hb _ (by positivity)) hs.le
    _ = b := by field_simp

theorem tendsto_residue : Tendsto R.price atTop (𝓝 R.residue) := by
  have h : Antitone fun s ↦ R.price (max s 1) := fun _ _ h ↦
    R.antitone (by positivity) (max_le_max h le_rfl)
  refine (tendsto_atTop_ciInf h R.below).congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
  rw [max_eq_left hs]

theorem squeeze {s : ℝ} (hs : 0 < s) : R.residue ≤ R.price s ∧ R.price s ≤ R.generic := by
  constructor
  · exact (ciInf_le R.below s).trans (R.antitone hs <| le_max_left _ _)
  · have h : 1 / max (1/s) 1 ≤ s := by
      rw [div_le_iff₀ (by positivity : 0 < max (1/s) 1)]
      exact (div_le_iff₀' hs).mp (le_max_left _ _)
    exact (R.antitone (by positivity) h).trans <| le_ciSup R.above (1/s)

end Ray
end SpectralResidue
