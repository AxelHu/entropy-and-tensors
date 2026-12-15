import FixedSlices.Colors
import FixedSlices.Support

/-! Separated packs at a common scale. No common length is required. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


def uniform (B : Type u) [Fintype B] [Nonempty B] : Law B where
  p _ := (Fintype.card B : ℝ)⁻¹
  nn _ := by positivity
  total := by
    simp only [sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

lemma uniform_pos [Nonempty B] (x : B) : 0 < (uniform B).p x :=
  inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

lemma uniform_H [Nonempty B] : (uniform B).H id = Real.log (Fintype.card B) := by
  rw [DiagonalDimension.H_id]
  simp only [uniform,Real.log_inv,neg_neg,mean_const]

structure Pack (D : SIFS A E) (B : Type u) where
  r : ℝ
  word : B → List A
  pos : 0 < r
  small : r < 1
  ratio : ∀ x, D.rat (word x) = r
  far : ∀ x y, x ≠ y → (gap D : ℝ) < ‖center D (word x) - center D (word y)‖

namespace Pack
variable {D : SIFS A E} (p : Pack D B)

def map (x : B) (z : E) := (p.word x).foldr D.letter z
def length := -Real.log p.r

omit [Fintype B] in
lemma length_pos : 0 < p.length := neg_pos.mpr (Real.log_neg p.pos p.small)

omit [Fintype B] in
lemma formula (x : B) (z : E) :
    p.map x z = D.trn (p.word x) + p.r • D.rot (p.word x) z := by
  rw [map,D.act,p.ratio]

omit [Fintype B] in
lemma distance (x : B) (z w : E) : ‖p.map x z - p.map x w‖ = p.r * ‖z-w‖ := by
  rw [p.formula,p.formula,add_sub_add_left_eq_sub,←smul_sub,←map_sub,
    norm_smul,Real.norm_eq_abs,abs_of_pos p.pos,LinearIsometryEquiv.norm_map]

omit [Fintype B] in
lemma preserves {X : Set E} (h : ∀ a, Set.MapsTo (D.letter a) X X) (x : B) :
    Set.MapsTo (p.map x) X X := word_maps h _

omit [Fintype B] in
lemma bound (x : B) {z : E} (hz : ‖z‖ ≤ (D.radius:ℝ)) : ‖p.map x z‖ ≤ (D.radius:ℝ) := by
  rw [p.formula]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos p.pos,LinearIsometryEquiv.norm_map]
  have hb := D.trn_cap (p.word x)
  rw [p.ratio] at hb
  linarith only [hb,mul_le_mul_of_nonneg_left hz p.pos.le]

omit [Fintype B] in
lemma spread {x y : B} (h : x ≠ y) {z w : E}
    (hz : ‖z‖ ≤ (D.radius:ℝ)) (hw : ‖w‖ ≤ (D.radius:ℝ)) :
    p.r * ((finrank ℝ E:ℝ)+1) < ‖p.map x z - p.map y w‖ := by
  have hf := p.far x y h
  rw [center,center,p.ratio,p.ratio,←smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr p.pos),lt_inv_mul_iff₀ p.pos] at hf
  have hh := (mul_lt_mul_of_pos_left (gap_gt D) p.pos).trans hf
  have hu := dist_triangle (p.map x 0) (p.map x z) (p.map y 0)
  have hv := dist_triangle (p.map x z) (p.map y w) (p.map y 0)
  simp only [dist_eq_norm,p.distance,sub_zero,zero_sub,norm_neg] at hu hv
  have he (i : B) : p.map i 0 = D.trn (p.word i) := by simp [p.formula]
  rw [he x,he y] at hu
  rw [he y] at hv
  linarith only [hh,hu,hv,mul_le_mul_of_nonneg_left hz p.pos.le,
    mul_le_mul_of_nonneg_left hw p.pos.le]

variable [Nonempty B]
def sys : SIFS B E where
  μ := uniform B
  pos := uniform_pos
  r _ := p.r
  U x := D.rot (p.word x)
  b x := D.trn (p.word x)
  rpos _ := p.pos
  rlt _ := p.small

lemma letter (x : B) : p.sys.letter x = p.map x :=
  funext fun z => (p.formula x z).symm

lemma time : p.sys.chi = p.length := mean_const (uniform B) p.length

end Pack
end FixedSlices
