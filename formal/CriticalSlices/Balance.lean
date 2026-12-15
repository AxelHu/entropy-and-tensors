import CriticalSlices.Menu

/-! Pad each chosen guard on the far side of the separated word so
all branches have exactly the same scale. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset MeasureTheory Metric
open scoped Classical RealInnerProductSpace
universe v u
variable {A B : Type u} [Fintype A] [Fintype B] {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
variable {D : SIFS A E} {V S : Submodule ℝ E} {d δ η t R C : ℝ}

omit [FiniteDimensional ℝ E] in
lemma total_rat (D : SIFS A E) (H : Finset (List A)) :
    ∃ v, D.rat v = ∏ w ∈ H, D.rat w := by
  induction H using Finset.induction_on with
  | empty => exact ⟨[],by simp [SIFS.rat]⟩
  | @insert a s ha ih =>
    obtain ⟨v,hv⟩ := ih
    exact ⟨a++v,by rw [D.rat_append,hv,prod_insert ha]⟩

namespace Menu
variable (l : Menu D V S)

def wait := -Real.log (∏ w ∈ l.H, D.rat w)

lemma wait_nonneg : 0 ≤ l.wait := by
  obtain ⟨v,hv⟩ := total_rat D l.H
  rw [wait,←hv]
  exact neg_nonneg.mpr (Real.log_nonpos (rat_pos D v).le (rat_le D v))

lemma pad {w : List A} (h : w ∈ l.H) :
    ∃ v, Real.exp (-l.wait) = D.rat w * D.rat v := by
  obtain ⟨v,hv⟩ := total_rat D (l.H.erase w)
  refine ⟨v,?_⟩
  rw [wait,neg_neg,Real.exp_log (prod_pos fun _ _ => rat_pos D _),hv,mul_prod_erase _ _ h]

end Menu

lemma shadow_word (V : Submodule ℝ E) (w : List A) (x y : E) :
    ‖shadow V (w.foldr D.letter x - w.foldr D.letter y)‖ =
      D.rat w * ‖shadow (turn V (D.rot w)) (x-y)‖ := by
  rw [D.act,D.act,add_sub_add_left_eq_sub,←smul_sub,←map_sub,map_smul,turn_shadow,
    norm_smul,Real.norm_eq_abs,abs_of_pos (rat_pos D _),LinearIsometryEquiv.norm_map]

omit [FiniteDimensional ℝ E] in
lemma norm_word (w : List A) (x y : E) :
    ‖w.foldr D.letter x - w.foldr D.letter y‖ = D.rat w * ‖x-y‖ := by
  rw [D.act,D.act,add_sub_add_left_eq_sub,←smul_sub,←map_sub,
    norm_smul,Real.norm_eq_abs,abs_of_pos (rat_pos D _),LinearIsometryEquiv.norm_map]

omit [FiniteDimensional ℝ E] in
lemma bound_word (w : List A) {x : E} (h : ‖x‖ ≤ (D.radius:ℝ)) :
    ‖w.foldr D.letter x‖ ≤ (D.radius:ℝ) := by
  rw [D.act]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (rat_pos D _),LinearIsometryEquiv.norm_map]
  linarith only [D.trn_cap w,mul_le_mul_of_nonneg_left h (rat_pos D w).le]

namespace Pack
omit [Fintype B] in
lemma shadow_centres (p : Pack D B) (V : Submodule ℝ E) {x y : B}
    {z w : E} (hz : ‖z‖ ≤ (D.radius:ℝ)) (hw : ‖w‖ ≤ (D.radius:ℝ))
    (hh : ‖shadow V (p.map x z-p.map y w)‖ ≤ p.r) :
    ‖shadow V (Menu.base p x-Menu.base p y)‖ ≤ aperture D := by
  rw [Menu.base,Menu.base,center,center,p.ratio,p.ratio,←smul_sub,map_smul,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p.pos),inv_mul_le_iff₀ p.pos]
  let f (i : B) (u : E) := shadow V (p.map i u)
  have he (i : B) : f i 0 = shadow V (D.trn (p.word i)) := by simp [f,p.formula]
  have hu := dist_triangle (f x 0) (f x z) (f y 0)
  have hv := dist_triangle (f x z) (f y w) (f y 0)
  have hb (i : B) (u : E) : dist (f i 0) (f i u) ≤ p.r * ‖u‖ := by
    rw [dist_eq_norm]
    unfold f
    rw [←map_sub]
    exact (shadow_bound _ _).trans_eq (by rw [p.distance,zero_sub,norm_neg])
  have ha : ‖shadow V (D.trn (p.word x)-D.trn (p.word y))‖ = dist (f x 0) (f y 0) := by
    rw [he,he,dist_eq_norm,map_sub]
  rw [ha]
  rw [dist_comm (f y w)] at hv
  rw [map_sub,←dist_eq_norm] at hh
  change dist (f x z) (f y w) ≤ p.r at hh
  unfold aperture
  linarith only [hh,hu,hv,hb x z,hb y w,mul_le_mul_of_nonneg_left hz p.pos.le,
    mul_le_mul_of_nonneg_left hw p.pos.le]

end Pack
end FixedSlices
