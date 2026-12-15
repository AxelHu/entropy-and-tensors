import CriticalSlices.Chase
import FixedSlices.Coding

/-! At a given prefix a small projected ball chooses just one projected cell. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]


namespace Pack
variable {D : SIFS A E} (p : Pack D B) (V : Space E)

omit [Fintype B] in
lemma projected_distance (hv : D.Stable V) (x : B) (z w : E) :
    dist (shadow V (p.map x z)) (shadow V (p.map x w)) =
      p.r * dist (shadow V z) (shadow V w) := by
  rw [dist_eq_norm,dist_eq_norm,←map_sub,←map_sub,p.formula,p.formula,add_sub_add_left_eq_sub,
    ←smul_sub,←map_sub,map_smul,turn_shadow,stable_list D V hv,norm_smul,Real.norm_eq_abs,
    abs_of_pos p.pos,LinearIsometryEquiv.norm_map]

omit [Fintype B] in
lemma projected_spread {b : ℝ} (h : p.Slim V b) {x y : B} (hn : p.shade V x ≠ p.shade V y)
    {z w : E} (hz : ‖z‖ ≤ (D.radius:ℝ)) (hw : ‖w‖ ≤ (D.radius:ℝ)) :
    p.r < dist (shadow V (p.map x z)) (shadow V (p.map y w)) := by
  have hf := h.2 x y hn
  rw [center,center,p.ratio,p.ratio,map_smul,map_smul,←smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr p.pos),lt_inv_mul_iff₀ p.pos] at hf
  have hh := (mul_lt_mul_of_pos_left (gap_gt D) p.pos).trans hf
  let f (i : B) (u : E) := shadow V (p.map i u)
  have he (i : B) : f i 0 = shadow V (D.trn (p.word i)) := by simp [f,p.formula]
  have hu := dist_triangle (f x 0) (f x z) (f y 0)
  have hv := dist_triangle (f x z) (f y w) (f y 0)
  have hb (i : B) (u : E) : dist (f i 0) (f i u) ≤ p.r * ‖u‖ := by
    rw [dist_eq_norm]
    unfold f
    rw [←map_sub]
    exact (shadow_bound _ _).trans_eq (by rw [p.distance,zero_sub,norm_neg])
  have ha : dist (f x 0) (f y 0) = ‖shadow V (D.trn (p.word x)) - shadow V (D.trn (p.word y))‖ := by
    rw [he,he,dist_eq_norm]
  rw [←ha] at hh
  rw [dist_comm (f y w)] at hv
  change p.r < dist (f x z) (f y w)
  linarith only [hh,hu,hv,hb x z,hb y w,mul_le_mul_of_nonneg_left hz p.pos.le,
    mul_le_mul_of_nonneg_left hw p.pos.le,mul_nonneg p.pos.le
      (Nat.cast_nonneg (α:=ℝ) (finrank ℝ E))]

end Pack
namespace Tower
variable {D : SIFS A E} {W : Space E} {d b : ℝ} (s : Tower D ⊥ d)

lemma shadow_run (h : D.Stable W) (x : s.Path) (n : ℕ) (z w : E) :
    dist (shadow W (s.run x n z)) (shadow W (s.run x n w)) =
      s.time.r n * dist (shadow W z) (shadow W w) := by
  induction n generalizing z w with
  | zero => simp [run]
  | succ n ih => rw [run,ih,s.scale,mul_assoc,Pack.projected_distance _ _ h]

lemma one_shade (h : D.Stable W) (hc : ∀ i, (s.p i).Slim W b)
    (x y : s.Path) {n : ℕ} (hp : ∀ i < n, x i = y i)
    (he : dist (shadow W (s.code x)) (shadow W (s.code y)) ≤ s.time.r (n+1)) :
    (s.p n).shade W (x n) = (s.p n).shade W (y n) := by
  by_contra hn
  obtain ⟨u,hu,hx⟩ := s.tail x (n+1)
  obtain ⟨v,hv,hy⟩ := s.tail y (n+1)
  rw [hx,hy,run,run,s.agree hp,s.shadow_run h,s.scale] at he
  exact ((s.p n).projected_spread W (hc n) hn hu hv).not_ge
    (le_of_mul_le_mul_left he (s.time.r_pos n))

end Tower
end FixedSlices
