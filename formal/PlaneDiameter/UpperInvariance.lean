import PlaneDiameter.UpperEndpoints

/-! Isometric invariance of the actual upper certificates and of the
ordered marks, including reversed orientation. This is the basis of the
sorted-triple reduction for the finite table. -/

namespace PlaneDiameter.UpperInvariance

open Complex

noncomputable def rotate (a : ℝ) (x : ℂ) : ℂ := turn a*x

theorem rotate_iso (a : ℝ) : Isometry (rotate a) := by
  apply Isometry.of_dist_eq
  intro x y
  simp only [dist_eq_norm,rotate,← mul_sub,Complex.norm_mul,norm_turn,one_mul]

theorem conjugate_iso : Isometry (starRingEnd ℂ) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← map_sub,Complex.norm_conj]

theorem test_image {G : Set ℂ} {M : ℝ} (f : ℂ → ℂ) (hf : Isometry f)
    (h : UpperTest G M) : UpperTest (f '' G) M := by
  obtain ⟨⟨κ,_,z,D,y,hG,h₀,h₁,h₂,h₃⟩⟩ := h
  refine ⟨⟨κ,inferInstance,z,D,f ∘ y,?_,h₀,h₁,?_,h₃⟩⟩
  · rw [hG,Set.range_comp]
  · intro i j
    simp only [dm,Function.comp_apply,hf.dist_eq]
    exact h₂ i j

theorem marks_angle {G : Set ℂ} {c z : ℂ} {s a a' w : ℝ}
    (h : Marks G s c z a w) (ha : turn a' = turn a) : Marks G s c z a' w := by
  obtain ⟨m,hm,h₀,h₁,h₂⟩ := h
  refine ⟨m,hm,h₀,h₁,fun i hi => ?_⟩
  rw [turn_add,ha,← turn_add]
  exact h₂ i hi

theorem marks_rotate (t : ℝ) {G : Set ℂ} {c z : ℂ} {s a w : ℝ}
    (h : Marks G s c z a w) :
    Marks (rotate t '' G) s (rotate t c) z (t+a) w := by
  obtain ⟨m,hm,h₀,h₁,h₂⟩ := h
  refine ⟨m,hm,h₀,h₁,fun i hi => ?_⟩
  refine ⟨_,h₂ i hi,?_⟩
  unfold rotate
  rw [mul_add,← mul_assoc,← turn_add,← add_assoc]

theorem conj_turn (a : ℝ) : starRingEnd ℂ (turn a) = turn (-a) := by
  unfold turn
  rw [← exp_conj, map_mul,conj_ofReal,conj_I, mul_neg,ofReal_neg,neg_mul]

theorem marks_reflect {G : Set ℂ} {c z : ℂ} {s a w : ℝ}
    (h : Marks G s c z a w) :
    Marks (starRingEnd ℂ '' G) s (starRingEnd ℂ c) (starRingEnd ℂ z) (-a-w) w := by
  obtain ⟨m,hm,h₀,h₁,h₂⟩ := h
  refine ⟨m,hm,h₀,h₁,fun i hi => ?_⟩
  refine ⟨_,h₂ (m-i) (Nat.sub_le _ _),?_⟩
  rw [map_add,map_mul,conj_turn]
  have hA : -(a + ((m-i:ℕ):ℝ)*(w/m)) = -a-w+(i:ℝ)*(w/m) := by
    rw [Nat.cast_sub hi]
    have hR : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp
    ring
  rw [hA]

open scoped Real

def cycleParam (k : Param) : Param := fun j => k (j+1)
def mirrorParam (k : Param) : Param := fun j => k (-j-1)

private theorem turned_cycle (k : Param) (θ : ℝ) (j : Fin 3) :
    turn (angle (cycleParam k) θ j) = turn (-(2*π/3) + angle k θ (j+1)) := by
  have h₁ : j-1+1=j := by fin_cases j <;> decide
  have h₂ : (j+1)-1=j := by fin_cases j <;> decide
  have hs : slope (cycleParam k) j = slope k (j+1) := by
    unfold slope cycleParam
    rw [h₁,h₂]
  have ha : angle (cycleParam k) θ j =
      -(2*π/3)+angle k θ (j+1) + if j=2 then 2*π else 0 := by
    unfold angle
    rw [hs]
    linarith [UpperEndpoints.center_succ j]
  rw [ha]
  by_cases hj : j=2
  · rw [if_pos hj,UpperEndpoints.turn_period]
  · rw [if_neg hj,add_zero]

theorem panels_cycle {G : Set ℂ} {s θ : ℝ} {k : Param}
    (h : Panels G s k θ) :
    Panels (rotate (-(2*π/3)) '' G) s (cycleParam k) θ := by
  let t : ℝ := -(2*π/3)
  intro j
  obtain ⟨h₁,h₂⟩ := h (j+1)
  have hφ := turned_cycle k θ j
  have hc : rotate t (opposite k θ (j+1)) = opposite (cycleParam k) θ j := by
    unfold rotate opposite radial
    rw [Complex.real_smul,Complex.real_smul,hφ,turn_add]
    dsimp [t]
    ring
  have ha (δ : ℝ) : turn (angle (cycleParam k) θ j + δ) =
      turn (t+(angle k θ (j+1)+δ)) := by
    rw [turn_add,hφ,turn_add (-(2*π/3)),turn_add t,turn_add (angle k θ (j+1)),mul_assoc]
  constructor
  · rw [← hc]
    exact marks_angle (marks_rotate t h₁) (by simpa only [sub_eq_add_neg] using ha (-beta θ))
  · have m := marks_rotate t h₂
    simp only [rotate,mul_zero] at m
    exact marks_angle m (ha (2*beta θ))

private theorem center_mirror (j : Fin 3) :
    center j + center (-j) = if j=0 then 0 else 2*π := by
  fin_cases j
  · change center 0 + center 0 = if (0:Fin 3)=0 then 0 else 2*π
    rw [if_pos rfl]
    norm_num [center]
  · change center 1 + center 2 = if (1:Fin 3)=0 then 0 else 2*π
    rw [if_neg (by decide)]
    norm_num [center]
    ring
  · change center 2 + center 1 = if (2:Fin 3)=0 then 0 else 2*π
    rw [if_neg (by decide)]
    norm_num [center]
    ring

private theorem turned_mirror (k : Param) (θ : ℝ) (j : Fin 3) :
    turn (angle (mirrorParam k) θ j) = turn (-angle k θ (-j)) := by
  have h₁ : -(j-1)-1 = -j := by fin_cases j <;> decide
  have hs : slope (mirrorParam k) j = -slope k (-j) := by
    unfold slope mirrorParam
    rw [h₁]
    ring
  have ha : angle (mirrorParam k) θ j =
      -angle k θ (-j) + if j=0 then 0 else 2*π := by
    unfold angle
    rw [hs]
    linarith [center_mirror j]
  rw [ha]
  by_cases hj : j=0
  · rw [if_pos hj,add_zero]
  · rw [if_neg hj,UpperEndpoints.turn_period]

theorem panels_mirror {G : Set ℂ} {s θ : ℝ} {k : Param} (hk : Triangle k)
    (h : Panels G s k θ) :
    Panels (starRingEnd ℂ '' G) s (mirrorParam k) θ := by
  intro j
  have hφ := turned_mirror k θ j
  have hc : starRingEnd ℂ (opposite k θ (-j)) = opposite (mirrorParam k) θ j := by
    simp only [opposite,radial,Complex.real_smul,map_neg,map_mul,conj_ofReal,conj_turn,hφ]
  have ha (δ : ℝ) : turn (angle (mirrorParam k) θ j + δ) =
      turn (-angle k θ (-j)+δ) := by rw [turn_add,hφ,← turn_add]
  constructor
  · rw [← hc,← map_one (starRingEnd ℂ)]
    refine marks_angle (marks_reflect (h (-j)).1) ?_
    rw [sub_eq_add_neg (angle (mirrorParam k) θ j),ha]
    congr 1
    ring
  · let l : Fin 3 := -j-1
    have hl : l+1 = -j := by fin_cases j <;> decide
    have HH := UpperEndpoints.outer_to_next_inner k hk θ l
    rw [hl] at HH
    have HH' := congrArg (starRingEnd ℂ) HH
    simp only [conj_turn] at HH'
    have mrk := marks_reflect (h l).2
    rw [map_zero,conj_ofReal] at mrk
    refine marks_angle mrk ?_
    rw [ha]
    calc
      _ = turn (-(angle k θ (-j) - 2*beta θ)) := by congr 1; ring
      _ = turn (-(angle k θ l + 2*beta θ + θ*(1-k l))) := HH'.symm
      _ = _ := by congr 1; ring

theorem cycle_triangle {k : Param} (h : Triangle k) : Triangle (cycleParam k) := by
  constructor
  · exact fun j => h.pos (j+1)
  · have hs := h.sum
    rw [Fin.sum_univ_three] at hs ⊢
    change k 1+k 2+k 0=1
    linarith

theorem mirror_triangle {k : Param} (h : Triangle k) : Triangle (mirrorParam k) := by
  constructor
  · exact fun j => h.pos (-j-1)
  · have hs := h.sum
    rw [Fin.sum_univ_three] at hs ⊢
    change k 2+k 1+k 0=1
    linarith

end PlaneDiameter.UpperInvariance
