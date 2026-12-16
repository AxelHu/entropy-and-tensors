import PrunedPins.Windows

/-! The same gaps work for every layer and every pin in the set. -/
open Finset
namespace PrunedPins
set_option maxHeartbeats 1200000

open Metric
noncomputable section

def Distances (x : Plane) := (dist x) '' F

def Gap (E : Set ℝ) (N : ℕ) := ∀ a w : ℝ, 0 ≤ a → 0 < w → w ≤ 3 →
    ∃ i < N, ∀ x ∈ cell a w N i, x ∉ E

theorem bounded {x : Plane} (hx : x ∈ F) : dist x 0 ≤ 2 := by
  rcases hx with rfl|⟨k,u,h,rfl⟩
  · simp
  refine (pt_small ((chosen _).1 h)).trans ?_
  exact div_le_self (by norm_num) (one_le_pow₀ (qo _))

theorem coded (x : Plane) (hx : x ∈ F) :
    ∃ j : ℕ, ∃ c h : ℝ, 0 < c ∧ ∀ y : Plane, obs j y = c*(dist x y)^2-h := by
  rcases hx with rfl|⟨k,u,_,rfl⟩
  · obtain ⟨j,h⟩ := indexed 0 0 1
    refine ⟨j,1,0,by norm_num,fun y => ?_⟩
    rw [h,quad,sqdist];simp
  · let n := 8^k
    obtain ⟨j,h⟩ := indexed u.1 u.2 ((B^n)^3)
    let c := Q n ^ 3
    let x := pt n u
    have hp := qp n
    refine ⟨j,c,c*(x 0^2+x 1^2),pow_pos hp 3,fun y => ?_⟩
    change obs j y = c*dist (pt n u) y ^ 2 - _
    rw [h,quad,sqdist]
    dsimp only [c,x]
    rw [pt0,pt1,Nat.cast_pow,qcast]
    field_simp;ring

theorem uniform_gap (x : Plane) (hx : x ∈ F) :
    ∃ N : ℕ, 1 < N ∧ Gap (Distances x) N := by
  obtain ⟨j,c,h,hc,he⟩ := coded x hx
  obtain ⟨m₀,avoid⟩ := avoids j
  obtain ⟨N,hN⟩ := exists_nat_gt (20 * cap j m₀ c + 1)
  have cp : 0 < cap j m₀ c := mul_pos (qp _) (by positivity)
  have hn : (1:ℝ) < N := by linarith
  have hn₀ : (0:ℝ) < N := by linarith
  have hn' : 1 < N := by exact_mod_cast hn
  refine ⟨N,hn',?_⟩
  intro a w ha hw sw
  by_cases far : 4 < a
  · refine ⟨0,by omega,?_⟩
    rintro _ ⟨l,_⟩ ⟨y,hy,rfl⟩
    simp only [Nat.cast_zero,zero_mul,add_zero] at l
    linarith [dist_triangle_right x y 0,bounded hx,bounded hy]
  have dg : 0 < c*((a+w)^2-a^2) := mul_pos hc (by nlinarith)
  have du : c*((a+w)^2-a^2) ≤ 49*c := by
    rw [mul_comm (49:ℝ)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hc.le
  obtain ⟨m,hm,e,l,t⟩ := rescale j m₀ dg du
  obtain ⟨b,hb⟩ := avoid m hm e
  obtain ⟨s,hs,hh⟩ := middle c h a w m b hw l
  obtain ⟨i,hi,hs'⟩ := select_cell hn₀ hw hs
  refine ⟨i,hi,?_⟩
  rintro _ hy ⟨y,hy',rfl⟩
  have dt : |dist x y - s| ≤ w/N := by
    rw [abs_sub_le_iff]
    obtain ⟨fl,fu⟩ := hs'
    obtain ⟨gl,gu⟩ := hy
    constructor <;> linarith
  have hn'' : 20 * (Q m * (c*((a+w)^2-a^2))) < N := by linarith
  have o := hh _ (test_change hn₀ hc ha hw (cell_sub hw hi hy) hs dt hn'')
  apply hb y hy'
  rw [he];exact o
end

end PrunedPins
