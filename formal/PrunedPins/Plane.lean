import PrunedPins.Assouad

/-! All planar sets have admissible exponent two. -/
open Finset
namespace PrunedPins
set_option maxHeartbeats 1200000

open Metric
noncomputable section

def ctr (x : Plane) (R r : ℝ) (p : Pair) : Plane :=
  !₂[x 0-R+(p.1:ℝ)*(r/2), x 1-R+(p.2:ℝ)*(r/2)]

theorem approx_1d {x y R r : ℝ} (hr : 0 < r) (hd : dist x y ≤ R) :
    ∃ i ∈ range (⌊4*R/r⌋₊+1),
      |y-(x-R+(i:ℝ)*(r/2))| ≤ r/2 := by
  rw [Real.dist_eq,abs_sub_le_iff] at hd
  let t := (y-(x-R))/(r/2)
  have h : 0 < r/2 := by linarith
  have hp : 0 ≤ t := div_nonneg (by linarith) h.le
  have hu : t ≤ 4*R/r := by
    dsimp [t];field_simp;linarith
  have l : (⌊t⌋₊:ℝ)*(r/2) ≤ y-(x-R) := (le_div_iff₀ h).mp (Nat.floor_le hp)
  have u : y-(x-R) < ((⌊t⌋₊:ℝ)+1)*(r/2) := (div_lt_iff₀ h).mp (Nat.lt_floor_add_one t)
  exact ⟨⌊t⌋₊,mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hu)),
    abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem plane_exponent (E : Set Plane) : Upper E 2 := by
  classical
  refine ⟨by norm_num,25,by norm_num,?_⟩
  intro x _ r R hr hrR _
  let I := range (⌊4*R/r⌋₊+1)
  refine ⟨(I ×ˢ I).image (ctr x R r),?_,?_⟩
  · rintro y ⟨_,hy⟩
    have h : dist x y ≤ R := (dist_comm _ _).trans_le (mem_closedBall.mp hy)
    obtain ⟨i,hi,il⟩ := approx_1d hr ((PiLp.dist_apply_le x y 0).trans h)
    obtain ⟨j,hj,jl⟩ := approx_1d hr ((PiLp.dist_apply_le x y 1).trans h)
    refine ⟨ctr x R r (i,j),mem_image_of_mem _ (mem_product.mpr ⟨hi,hj⟩),?_⟩
    have a : |y 0 - ctr x R r (i,j) 0| ≤ r/2 := il
    have b : |y 1 - ctr x R r (i,j) 1| ≤ r/2 := jl
    have a' := pow_le_pow_left₀ (abs_nonneg _) a 2
    have b' := pow_le_pow_left₀ (abs_nonneg _) b 2
    rw [sq_abs] at a' b'
    have u := sqdist y (ctr x R r (i,j))
    nlinarith
  · have d := hr.trans_le hrR
    have a : (I.card:ℝ) ≤ 5*(R/r) := by
      rw [show I = range _ by rfl,card_range,Nat.cast_add,Nat.cast_one]
      linarith [Nat.floor_le (show 0 ≤ 4*R/r by positivity),(one_le_div hr).mpr hrR,
        show 4*R/r=4*(R/r) by ring]
    have p : ((image (ctr x R r) (I ×ˢ I)).card:ℝ) ≤ ((I ×ˢ I).card:ℝ) :=
      by exact_mod_cast (card_image_le (s := I ×ˢ I) (f := ctr x R r))
    refine p.trans ?_
    rw [card_product,Nat.cast_mul,Real.rpow_two]
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) a 2]
end

end PrunedPins
