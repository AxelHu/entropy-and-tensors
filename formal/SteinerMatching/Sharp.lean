import SteinerMatching.Inflate

/-! The constant cannot be lowered, even for distinct points. -/
noncomputable section
open Finset Module
namespace SteinerMatching
set_option maxHeartbeats 1400000
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma margin {d : ℝ} (hd : 0 < d) {c : ℝ} (hc : c < factor d) :
    ∃ δ : ℝ, 0 < δ ∧ max c 0*(Real.sqrt 2+2*δ)<2*Real.sqrt (d/(d+1)) := by
  let r := Real.sqrt (d/(d+1))
  have hp : 0 < factor d := by unfold factor; positivity
  have hr : 0 < r := by unfold r;positivity
  have hm : (factor d*Real.sqrt 2)^2=(2*r)^2 := by
    rw [mul_pow,mul_pow,factor,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
      show r^2=d/(d+1) from Real.sq_sqrt (by positivity)]
    ring
  have he : factor d*Real.sqrt 2=2*r := by
    nlinarith [show 0<factor d*Real.sqrt 2 by positivity]
  let b := max c 0
  have h : 0 ≤ b := le_max_right _ _
  have hg : 0 < 2*r-b*Real.sqrt 2 := by
    rw [← he]
    exact sub_pos.mpr (mul_lt_mul_of_pos_right (max_lt hc hp) (by positivity))
  let t := (2*r-b*Real.sqrt 2)/(4*(1+b))
  have ht : 0<t := by unfold t;positivity
  refine ⟨t,ht,?_⟩
  change b*(Real.sqrt 2+2*t)<2*r
  have hb : t*(4*(1+b))=2*r-b*Real.sqrt 2 := div_mul_cancel₀ _ (by positivity)
  nlinarith [mul_nonneg ht.le h]

theorem factor_sharp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : 3 ≤ finrank ℝ E) (c : ℝ) (hc : c < factor (finrank ℝ E)) :
    ∃ x : Fin (finrank ℝ E+1) × Bool → E, Function.Injective x ∧
      ∀ y : E, ∀ σ : Fin (finrank ℝ E+1) × Bool → Fin (finrank ℝ E+1) × Bool,
        c*(∑ i, dist (x i) (x (σ i))) < 2*(∑ i, dist (x i) y) := by
  let d := finrank ℝ E
  have hp : 0 < (d : ℝ) := by exact_mod_cast show 0 < d from lt_of_lt_of_le (by decide) hd
  let r := Real.sqrt ((d : ℝ)/(d+1))
  have hr : 0 < r := by unfold r;positivity
  have hr' : r ≤ 1 := by
    rw [show r=Real.sqrt ((d : ℝ)/(d+1)) from rfl,Real.sqrt_le_one,div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨p,hs,hn,h⟩ := centered_simplex E (d:=d) rfl
  have he (i) : ‖p i‖=r := by unfold r; rw [← hn,Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨δ,ha,hc'⟩ := margin hp hc
  obtain ⟨f,hf,hi,hb⟩ := inflated_simplex hr hr' ha p he h
  refine ⟨fun i => f i • p i.1,hi,?_⟩
  intro y σ
  have hz : ∑ i : Fin (d+1) × Bool, p i.1=0 := by
    rw [Fintype.sum_prod_type]
    simp [two_smul,sum_add_distrib,hs]
  have hv := inflate_star hr (fun i : Fin (d+1) × Bool => p i.1) (fun i => he i.1) hz f hf y
  have hj (i) : c*dist (f i • p i.1) (f (σ i) • p (σ i).1)<2*r :=
    (mul_le_mul (le_max_left c 0) (hb i (σ i)) dist_nonneg (le_max_right _ _)).trans_lt hc'
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ)≤2))
  rw [mul_sum,mul_sum]
  exact sum_lt_sum_of_nonempty univ_nonempty (fun i _ => hj i)

end SteinerMatching
