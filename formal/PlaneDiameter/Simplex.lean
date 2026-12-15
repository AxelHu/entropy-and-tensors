import PlaneDiameter.Tiling
import PlaneDiameter.Bearing

/-! Parameter rounding and its uniform effect on the labelled boundary. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

lemma triangulate {m : ℕ} {k : Param} (hm : 0 < m) (hk : Triangle k) :
    Cell m k := by
  let u (j : Fin 3) := ⌊(m:ℝ)*k j⌋₊
  let v (j : Fin 3) := (m:ℝ)*k j-(u j:ℝ)
  have hv (j) : 0 ≤ v j := sub_nonneg.mpr (Nat.floor_le
    (mul_nonneg (Nat.cast_nonneg _) (hk.pos _)))
  have hr (j) : v j < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)
  have he : (∑ i, v i) = m - ∑ i, (u i:ℝ) := by
    unfold v
    rw [sum_sub_distrib,← mul_sum,hk.sum,mul_one]
  have hs : 0 ≤ m - ∑ i, (u i:ℝ) := he ▸ sum_nonneg (fun j _ => hv j)
  have hu : m - (∑ i, (u i:ℝ)) < 3 := by
    rw [← he,Fin.sum_univ_three]; linarith [hr 0,hr 1,hr 2]
  have h1 : ∑ i, u i ≤ m := by exact_mod_cast sub_nonneg.mp hs
  have h2 : m < (∑ i, u i)+3 := by exact_mod_cast sub_lt_iff_lt_add'.mp hu
  rcases (show (∑ i, u i) = m ∨ (∑ i, u i)+1=m ∨ (∑ i, u i)+2=m by omega) with h|h|h
  · have hi : ∑ i, (u i:ℝ)=m := by exact_mod_cast h
    refine tile_from hm hk (fun _ => u) (fun _ => hi) ?_ ?_
    · intro j
      have hz := single_le_sum (f:=v) (fun l _ => hv l) (mem_univ j)
      rw [he,hi] at hz
      simp only [avg,← sum_mul,hk.sum,one_mul]
      have := hv j
      unfold v at hz this
      linarith
    · intro j i l
      norm_num
  · have hi : (∑ i, (u i:ℝ))+1=m := by exact_mod_cast h
    exact tile_lower hm u hi (w:=v) ⟨hv,by linarith⟩ (fun _ => rfl)
  · have hi : (∑ i, (u i:ℝ))+2=m := by exact_mod_cast h
    refine tile_upper hm u hi (w:=fun j => 1-v j)
      ⟨fun j => sub_nonneg.mpr (hr j).le,?_⟩ (fun _ => rfl)
    rw [sum_sub_distrib]
    norm_num
    linarith

lemma angular_cover {k : Param} {g : ι → Param} {w : ι → ℝ} {m θ : ℝ}
    (hθ : θ ∈ Icc (0:ℝ) π) (r : Local k g w (1/m)) :
    Common (trace k θ) (fun i => trace (g i) θ) w (θ^2/(30*m^2)) := by
  intro z hz
  obtain ⟨v,f,hn,hf,hz,hh⟩ := rotate_label hθ hz r
  refine ⟨fun i => turn (f (g i))*v, fun i => hh _, ?_⟩
  rw [hz]
  have h := angular_mean r.law hf.center hf.close 0 v hn
  simp only [zero_add] at h
  refine h.trans ?_
  rw [show 29/50*(θ*(2*(1/m)/3))^2/8 = 29/900 * (θ/m)^2 by ring,
      show θ^2/(30*m^2) = 1/30 * (θ/m)^2 by ring]
  linarith [sq_nonneg (θ/m)]
