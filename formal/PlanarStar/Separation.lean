import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A finite alternative for an upper envelope of convex functions. -/
open Finset
noncomputable section
namespace PlanarStar
set_option maxHeartbeats 650000
variable {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E]

lemma alternative (R : E → ι → ℝ) (hz : R 0 = 0)
    (hc : ∀ x y : E, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
      ∀ i, R (a • x + b • y) i ≤ a*R x i+b*R y i)
    (hn : ∀ x, ∃ i, 0 ≤ R x i) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i,w i) = 1 ∧
      ∀ x, 0 ≤ ∑ i,w i*R x i := by
  classical
  let V := {v : ι → ℝ | ∃ x, ∀ i, R x i < v i}
  have hO : IsOpen V := by
    unfold V
    simp only [Set.setOf_exists,Set.setOf_forall]
    exact isOpen_iUnion fun _ => isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (continuous_apply i)
  have hC : Convex ℝ V := by
    rintro v ⟨x,hx⟩ w ⟨y,hy⟩ a b ha hb hs
    refine ⟨a • x+b • y,fun i => lt_of_le_of_lt (hc x y a b ha hb hs i) ?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl|ha'
    · simpa [show b=1 from by linarith] using hy i
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx i) ha')
      (mul_le_mul_of_nonneg_left (hy i).le hb)
  have hd : (0:ι → ℝ) ∉ V := by
    rintro ⟨x,hx⟩
    obtain ⟨i,hi⟩ := hn x
    exact hi.not_gt (hx i)
  obtain ⟨g,hg⟩ := geometric_hahn_banach_point_open hC hO hd
  rw [map_zero] at hg
  let o := fun _ : ι => (1:ℝ)
  have ho : 0 < g o := hg _ ⟨0,fun i => by rw [hz];exact one_pos⟩
  have hgc (v : ι → ℝ) (x : E) (h : ∀ i,R x i ≤ v i) : 0 ≤ g v := by
    by_contra! he
    let t := -g v/(2*g o)
    have ht : 0 < t := by exact div_pos (neg_pos.mpr he) (by positivity)
    have hm : t*(2*g o) = -g v := div_mul_cancel₀ _ (by positivity)
    have hp := hg (v+t • o) ⟨x,fun i => by
      simp [o];linarith [h i]⟩
    rw [map_add,map_smul,smul_eq_mul] at hp
    linarith
  let w := fun i => g (Pi.single i 1)/g o
  have he (v : ι → ℝ) : ∑ i,w i*v i = g v/g o := by
    have hv : (∑ i, v i • (Pi.single i 1 : ι → ℝ)) = v := by
      ext j;simp [sum_apply,Pi.single_apply]
    have h₁ := congrArg g hv
    rw [map_sum] at h₁
    simp only [map_smul,smul_eq_mul] at h₁
    unfold w
    rw [eq_div_iff ho.ne',sum_mul,← h₁]
    apply sum_congr rfl; intro i _
    rw [mul_comm _ (v i),mul_assoc,div_mul_cancel₀ _ ho.ne']
  refine ⟨w,fun i => div_nonneg (hgc _ 0 ?_) ho.le,?_,fun x => by
    rw [he]; exact div_nonneg (hgc _ x (fun _ => le_rfl)) ho.le⟩
  · intro j;rw [hz];simp [Pi.single_apply];split <;> norm_num
  · simpa [o,div_self ho.ne'] using he o

end PlanarStar
