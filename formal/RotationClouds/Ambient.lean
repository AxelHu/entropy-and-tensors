import RotationClouds.Cover

/-! A finite Euclidean grid bounds every upper local exponent by the ambient dimension. -/
noncomputable section
namespace RotationClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

lemma coord_le (y x : Space) (i : Fin 3) : |y i - x i| ≤ dist y x := by
  rw [← sq_le_sq₀ (abs_nonneg _) dist_nonneg,sq_abs,dist_sq]
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (y 0-x 0),sq_nonneg (y 1-x 1),
    sq_nonneg (y 2-x 2)]

lemma grid_coord {x y R r : ℝ} (h : |y-x| ≤ R) (hr : 0 < r) :
    ∃ j : Fin (⌊4*R/r⌋₊+1), |y-(x-R+j.val*(r/2))| ≤ r/2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  let t := (y-x+R)/(r/2)
  have he : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht : t ≤ 4*R/r := by
    rw [show t = (2*(y-x+R))/r by unfold t; ring]
    exact div_le_div_of_nonneg_right (by linarith) hr.le
  refine ⟨⟨⌊t⌋₊,Nat.lt_succ_of_le (Nat.floor_mono ht)⟩,?_⟩
  have h₀ := (le_div_iff₀ (by linarith : 0 < r/2)).mp (Nat.floor_le he)
  have h₁ := (div_lt_iff₀ (by linarith : 0 < r/2)).mp (Nat.lt_floor_add_one t)
  change |y-(x-R+↑⌊t⌋₊*(r/2))| ≤ r/2
  change (⌊t⌋₊:ℝ)*(r/2) ≤ y-x+R at h₀
  apply abs_le.mpr
  constructor <;> linarith

lemma grid (x : Space) (K : Set Space) {R r : ℝ} (hr : 0 < r) :
    externalCoveringNumber r.toNNReal (K ∩ closedBall x R) ≤
      (((⌊4*R/r⌋₊+1)^3:ℕ):ℕ∞) := by
  let J := Fin 3 → Fin (⌊4*R/r⌋₊+1)
  let f : J → Space := fun j => WithLp.toLp 2 fun i => x i - R + (j i).val*(r/2)
  refine (labels (r:=r) (K:=K ∩ closedBall x R) f ?_).trans ?_
  · rintro y ⟨_,hy⟩
    choose j hj using fun i => grid_coord ((coord_le y x i).trans (mem_closedBall.mp hy)) hr
    have he : ∀ i, (y i - f j i)^2 ≤ (r/2)^2 := by
      intro i
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hj i) 2
    refine ⟨j,?_⟩
    rw [← sq_le_sq₀ dist_nonneg hr.le,dist_sq]
    nlinarith [he 0,he 1,he 2]
  · simp [J]

lemma ambient (x : Space) (K : Set Space) {R r : ℝ} (hr : 0 < r) (h : r ≤ R) :
    (N (K ∩ closedBall x R) r:ℝ) ≤ 125*(R/r)^(3:ℝ) := by
  have h₀ : N (K ∩ closedBall x R) r ≤ (⌊4*R/r⌋₊+1)^3 := by
    simpa [N] using ENat.toNat_le_toNat (grid (R:=R) x K hr) (ENat.coe_ne_top _)
  have h₁ : (⌊4*R/r⌋₊:ℝ)+1 ≤ 5*(R/r) := by
    have ha := Nat.floor_le (by have : 0 < R := hr.trans_le h; positivity : 0 ≤ 4*R/r)
    linarith [show 1 ≤ R/r from (one_le_div hr).mpr h,
      show 4*R/r = 4*(R/r) by ring]
  have h₂ : (N (K ∩ closedBall x R) r:ℝ) ≤ ((⌊4*R/r⌋₊:ℝ)+1)^3 := by exact_mod_cast h₀
  refine (h₂.trans (pow_le_pow_left₀ (by positivity) h₁ 3)).trans_eq ?_
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  ring

end RotationClouds
