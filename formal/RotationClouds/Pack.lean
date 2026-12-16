import RotationClouds.Ambient
import RotationClouds.Freeness

/-! A ball of radius t^n contains a modularly separated binary tree level. -/
noncomputable section
namespace RotationClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

lemma orbit_norm (w : List Bool) : dist (orbit w) 0 = 1 := by
  induction w with
  | nil => exact north_dist
  | cons i w ih =>
    change dist (rot i (orbit w)) 0 = 1
    simpa [ih] using rot_dist i (orbit w) 0

lemma orbit_sep {u v : List Bool} (hn : u ≠ v) (hl : u.length = v.length) :
    1 / 5^u.length ≤ dist (orbit u) (orbit v) := by
  have h := lattice_sep (mt (numerator_inj hl) hn)
  rw [orbit_scale,orbit_scale,← hl,dist_smul₀,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (5:ℝ)^u.length)] at h
  exact (div_le_iff₀' (by positivity)).mpr h

variable {K : Set Space} {t : ℝ}

lemma mem_orbit (hf : Fixed (F t) K) (hv : north ∈ K) (w : List Bool) :
    (t^w.length) • orbit w ∈ K := by
  induction w with
  | nil => simpa [orbit] using hv
  | cons i w ih =>
    have h := hf.step (some i) ih
    rw [F,scale_rot,smul_smul] at h
    rw [List.length_cons,pow_succ']
    exact h

def cloud (t : ℝ) {n : ℕ} (u : Fin n → Bool) := (t^n) • orbit (List.ofFn u)

def small (t : ℝ) (n : ℕ) := t^n / (3*5^n)

lemma cloud_count (ht : 0 < t) (hf : Fixed (F t) K) (hv : north ∈ K) (n : ℕ) :
    ((2^n : ℕ):ℕ∞) ≤ externalCoveringNumber (small t n).toNNReal
      (K ∩ closedBall 0 (t^n)) := by
  rw [show (2:ℕ)^n = Fintype.card (Fin n → Bool) by simp]
  refine pack_lower (by unfold small; positivity) (cloud t) ?_ ?_
  · intro i
    constructor
    · simpa [cloud] using mem_orbit hf hv (List.ofFn i)
    · rw [cloud,mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (pow_pos ht _),← dist_zero_right,orbit_norm,mul_one]
  · intro i j hn
    have hs := orbit_sep (show List.ofFn i ≠ List.ofFn j from fun he => hn (List.ofFn_injective he))
      (by simp)
    rw [List.length_ofFn] at hs
    rw [cloud,cloud,dist_smul₀,Real.norm_eq_abs,abs_of_pos (pow_pos ht _)]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hs (pow_pos ht _).le)
    unfold small
    field_simp
    norm_num

lemma count (ht : 0 < t) (hf : Fixed (F t) K) (hv : north ∈ K) (n : ℕ) :
    (2:ℝ)^n ≤ (N (K ∩ closedBall 0 (t^n)) (small t n):ℝ) := by
  have he : externalCoveringNumber (small t n).toNNReal (K ∩ closedBall 0 (t^n)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.coe_ne_top _) (grid 0 K (by unfold small; positivity))
  have h := ENat.toNat_le_toNat (cloud_count ht hf hv n) he
  rw [ENat.toNat_coe] at h
  unfold N
  exact_mod_cast h

end RotationClouds
