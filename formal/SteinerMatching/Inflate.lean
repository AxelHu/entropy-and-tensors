import SteinerMatching.Simplex

/-! Two concentric copies of a centered simplex, with distinct sites. -/
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace SteinerMatching
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 1400000

lemma inflate_star [Fintype ι] {r : ℝ} (hr : 0 < r) (p : ι → E)
    (hn : ∀ i, ‖p i‖=r) (hs : ∑ i, p i=0) (f : ι → ℝ) (hf : ∀ i, 1 ≤ f i) (y : E) :
    (∑ _i : ι, r) ≤ ∑ i, dist (f i • p i) y := by
  have h (i) : r*r-⟪p i,y⟫ ≤ r*dist (f i • p i) y := by
    have hb := real_inner_le_norm (p i) (f i • p i-y)
    rw [hn,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn] at hb
    rw [dist_eq_norm]
    nlinarith [mul_le_mul_of_nonneg_right (hf i) (sq_nonneg r)]
  have hb := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [sum_sub_distrib,← sum_inner,hs,inner_zero_left,sub_zero,← mul_sum,← mul_sum] at hb
  exact le_of_mul_le_mul_left hb hr

lemma inflated_simplex {r δ : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (ha : 0 < δ)
    (p : ι → E) (hn : ∀ i, ‖p i‖=r) (h : ∀ i j, i≠j → dist (p i) (p j)^2=2) :
    ∃ f : ι × Bool → ℝ, (∀ i, 1 ≤ f i) ∧ Function.Injective (fun i => f i • p i.1) ∧
      (∀ i j, dist (f i • p i.1) (f j • p j.1) ≤ Real.sqrt 2+2*δ) := by
  let f : ι × Bool → ℝ := fun i => if i.2 then 1+δ else 1
  have hf (i) : 1 ≤ f i := by unfold f;split <;>linarith
  have h0 (i) : 0 < f i := by linarith [hf i]
  have hd (i : ι × Bool) : dist (f i • p i.1) (p i.1) ≤ δ := by
    rw [dist_eq_norm,show f i • p i.1-p i.1=(f i-1) • p i.1 by rw [sub_smul,one_smul],norm_smul,hn,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (hf i))]
    have : f i-1 ≤ δ := by unfold f;split <;>linarith
    nlinarith
  refine ⟨f,hf,?_,?_⟩
  · intro i j hij
    have hb := congrArg norm hij
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (h0 i),abs_of_pos (h0 j),hn,hn] at hb
    have he := mul_right_cancel₀ hr.ne' hb
    change f i • p i.1=f j • p j.1 at hij
    rw [← he] at hij
    apply Prod.ext
    · by_contra t
      have hp := smul_right_injective E (h0 i).ne' hij
      have hz := h i.1 j.1 t
      rw [hp,dist_self] at hz
      norm_num at hz
    unfold f at he
    cases h₁ : i.2 <;>cases h₂ : j.2 <;>simp [h₁,h₂] at he ⊢ <;>linarith
  intro i j
  have he : dist (p i.1) (p j.1) ≤ Real.sqrt 2 := by
    by_cases hij : i.1=j.1
    · rw [hij,dist_self];positivity
    exact (Real.le_sqrt (by positivity) (by norm_num)).mpr (h _ _ hij).le
  linarith only [he,hd i,hd j,dist_triangle (f i • p i.1) (p i.1) (f j • p j.1),
    dist_triangle (p i.1) (p j.1) (f j • p j.1),dist_comm (p j.1) (f j • p j.1)]

end SteinerMatching
