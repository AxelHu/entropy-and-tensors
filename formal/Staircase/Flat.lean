import Staircase.Lower

/-! All derivatives on the attractor are constant and diagonal; the shear is invisible to them. -/
open Finset
namespace Staircase
set_option maxHeartbeats 1200000

noncomputable section

lemma K_rest {z : E} (hz : z ∈ K) : z.2 ∈ rest := by
  by_cases h : z.2 ≤ 0
  · exact Or.inl h
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (not_le.mp h) r_lt
  obtain ⟨x,hx,e|⟨k,_,e⟩⟩ := split G F (K_invariant.trans (Set.union_comm _ _)) n hz
  · rw [e,G_vert] at hn
    exact False.elim ((not_lt_of_ge
      (mul_le_of_le_one_right (pow_pos r_pos n).le (K_sub hx).2.2)) hn)
  rw [e]
  exact Or.inr (Or.inr ⟨k,shelf k (K_sub hx)⟩)

lemma diagonal (z : E) (hz : z ∈ K) (v : E) :
    fderiv ℝ F z v = (r*v.1,b*v.2) ∧
    fderiv ℝ G z v = (b*v.1,r*v.2) := by
  rw [(F_deriv z).fderiv,(G_deriv z).fderiv]
  simp [DG,DF,X,Y,vzero (K_rest hz)]

theorem onto : Function.Surjective F ∧ Function.Surjective G := by
  constructor
  · rintro ⟨x,y⟩
    refine ⟨(x / r,(y - (1-b))/b),?_⟩
    norm_num [F,r,b]
    constructor <;> ring
  · rintro ⟨x,y⟩
    refine ⟨((x-(1-b)+r^2*stair (y/r))/b,y/r),?_⟩
    norm_num [G,r,b]
    constructor <;> ring
end

end Staircase
