import SteinerMatching.Upper
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! A regular simplex in any real inner product space of the prescribed dimension. -/
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace SteinerMatching
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 1400000

open scoped InnerProductSpace
variable [FiniteDimensional ℝ E]

lemma centered_simplex (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (hd : finrank ℝ E = d) :
    ∃ p : Fin (d+1) → E, (∑ i, p i)=0 ∧ (∀ i, ‖p i‖^2 = (d:ℝ)/(d+1)) ∧
      (∀ i j, i≠j → dist (p i) (p j)^2=2) := by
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
  have hu : ∑ i, u i = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    change ∑ i, (v i-n⁻¹ • m)=0
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,
      Nat.cast_add,Nat.cast_one]
    change m-n • n⁻¹ • m=0
    rw [smul_inv_smul₀ hn.ne',sub_self]
  have hup (i j) : ⟪u i,u j⟫ = (if i=j then 1 else 0)-n⁻¹ := by
    rw [Submodule.coe_inner]
    change ⟪v i-n⁻¹ • m,v j-n⁻¹ • m⟫=_
    rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm (v j) m,hv,hm,hm,hn',inv_mul_cancel₀ hn.ne']
    ring
  refine ⟨fun i => e (u i),?_,?_,?_⟩
  · rw [← map_sum,hu,map_zero]
  · intro i
    rw [e.norm_map,← real_inner_self_eq_norm_sq,hup,if_pos rfl]
    change 1-((d:ℝ)+1)⁻¹=(d:ℝ)/(d+1)
    field_simp;ring
  intro i j hij
  rw [dist_eq_norm,← map_sub,e.norm_map,norm_sub_sq_real,← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq,hup,hup,hup,if_pos rfl,if_pos rfl,if_neg hij]
  ring

end SteinerMatching
