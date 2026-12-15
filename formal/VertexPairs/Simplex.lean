import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! A regular simplex in any real inner product space of the prescribed dimension. -/
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace VertexPairs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 1400000

open scoped InnerProductSpace
variable [FiniteDimensional ℝ E]

def hit {ι : Type*} [DecidableEq ι] (i j : ι) : ℝ := if i = j then 1 else 0

@[simp] lemma hit_self {ι : Type*} [DecidableEq ι] (i : ι) : hit i i = 1 := if_pos rfl
lemma hit_comm {ι : Type*} [DecidableEq ι] (i j : ι) : hit i j = hit j i := by
  by_cases h : i = j
  · simp [h]
  · simp [hit,h,Ne.symm h]

def t : ℝ := Real.sqrt 2 / 2

lemma t_sq : t^2 = 1/2 := by
  unfold t
  rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

lemma simplex (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (hd : finrank ℝ E = d) :
    ∃ p : Fin (d+1) → E, ∀ i j, ⟪p i,p j⟫ = (hit i j - ((d:ℝ)+1)⁻¹)/2 := by
  let V := EuclideanSpace ℝ (Fin (d+1))
  let v : Fin (d+1) → V := fun i => EuclideanSpace.single i 1
  let m := ∑ i, v i
  let n : ℝ := (d:ℝ)+1
  have hn : 0 < n := by unfold n;positivity
  have hv (i j) : ⟪v i,v j⟫ = if i=j then 1 else 0 := by
    unfold v
    refine Eq.trans (EuclideanSpace.inner_single_left i (1:ℝ) (EuclideanSpace.single j 1)) ?_
    simp [EuclideanSpace.single,PiLp.single_apply]
  have hm (i) : ⟪v i,m⟫=1 := by simp [m,inner_sum,hv]
  have hn' : ⟪m,m⟫=n := by
    rw [show m=∑ i, v i from rfl,sum_inner]
    change ∑ i, ⟪v i,m⟫=n
    simp [hm,n]
  have hne : m ≠ 0 := fun h => by rw [h,inner_zero_left] at hn'; exact hn.ne hn'
  let W := (ℝ ∙ m)ᗮ
  haveI : Fact (finrank ℝ V = d+1) := ⟨by simp [V]⟩
  have he : finrank ℝ W = finrank ℝ E := by rw [hd];exact Submodule.finrank_orthogonal_span_singleton hne
  let e := (stdOrthonormalBasis ℝ W).equiv (stdOrthonormalBasis ℝ E) (finCongr he)
  let u : Fin (d+1) → W := fun i => ⟨v i-n⁻¹ • m,by
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    rw [inner_sub_left,hm,real_inner_smul_left,hn',inv_mul_cancel₀ hn.ne',sub_self]⟩
  have hup (i j) : ⟪u i,u j⟫ = (if i=j then 1 else 0)-n⁻¹ := by
    rw [Submodule.coe_inner]
    change ⟪v i-n⁻¹ • m,v j-n⁻¹ • m⟫=_
    rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm (v j) m,hv,hm,hm,hn',inv_mul_cancel₀ hn.ne']
    ring
  refine ⟨fun i => t • e (u i), fun i j => ?_⟩
  rw [real_inner_smul_left, real_inner_smul_right, e.inner_map_map,
    ← mul_assoc, ← sq, t_sq]
  erw [hup i j]
  unfold hit n
  ring

end VertexPairs
