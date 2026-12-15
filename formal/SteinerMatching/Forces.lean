import SteinerMatching.Covariance

/-! A balanced force certificate at a geometric median, including coincident sites.
The argument is finite: a quadratic upper bound replaces differentiation. -/
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace SteinerMatching
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 1400000

variable [Fintype ι]

lemma find_center [FiniteDimensional ℝ E] [Nonempty ι] (x : ι → E) :
    ∃ y : E, ∀ z : E, (∑ i, dist (x i) y) ≤ ∑ i, dist (x i) z := by
  let i := Classical.arbitrary ι
  let f := fun y => ∑ j, dist (x j) y
  have hc : Continuous f :=
    continuous_finset_sum _ (fun _ _ => continuous_const.dist continuous_id)
  have hn : x i ∈ Metric.closedBall (x i) (f (x i)) :=
    Metric.mem_closedBall.mpr (by rw [dist_self];exact sum_nonneg fun _ _ => dist_nonneg)
  obtain ⟨y,_,hy⟩ := (isCompact_closedBall (x i) (f (x i))).exists_isMinOn
    ⟨x i,hn⟩ hc.continuousOn
  refine ⟨y, fun z => ?_⟩
  by_cases hz : z ∈ Metric.closedBall (x i) (f (x i))
  · exact hy hz
  rw [Metric.mem_closedBall,dist_comm,not_le] at hz
  exact ((hy hn).trans hz.le).trans (single_le_sum (fun _ _ => dist_nonneg) (mem_univ i))

def dir (x : E) := ‖x‖⁻¹ • x
def atom (x : E) : ℝ := if ‖x‖ = 0 then 1 else 0

lemma force_upper (x v : E) {t : ℝ} (ht : 0 < t) :
    ‖x-t • v‖ ≤ ‖x‖ + t*(atom x*‖v‖-⟪dir x,v⟫) + t^2*(‖v‖^2/(2*‖x‖)) := by
  by_cases hx : x=0
  · subst x
    simp [dir,atom,norm_smul_of_nonneg ht.le]
  have h := norm_pos_iff.mpr hx
  have hi := norm_sub_sq_real x (t • v)
  rw [real_inner_smul_right,norm_smul_of_nonneg ht.le] at hi
  have hn := sq_nonneg (‖x-t • v‖-‖x‖)
  rw [atom,if_neg h.ne',dir,real_inner_smul_left]
  field_simp
  linarith only [hi,hn]

lemma norm_force (u : E) {m : ℝ} (h : ‖u‖ ≤ m) : ‖m⁻¹ • u‖ ≤ 1 := by
  rcases ((norm_nonneg _).trans h).eq_or_lt with hv|hv
  · rw [← hv,inv_zero,zero_smul,norm_zero]
    norm_num
  rw [norm_smul_of_nonneg (inv_nonneg.mpr hv.le)]
  exact inv_mul_le_iff₀ hv |>.2 (by simpa)

lemma stationary (x : ι → E) (h : ∀ y : E, (∑ i, ‖x i‖) ≤ ∑ i, ‖x i-y‖) :
    ‖∑ i, dir (x i)‖ ≤ ∑ i, atom (x i) := by
  let v := ∑ i, dir (x i)
  let B := ∑ i, ‖v‖^2/(2*‖x i‖)
  let m := ∑ i, atom (x i)
  change ‖v‖ ≤ m
  by_contra! hn
  have hm : 0 ≤ m := sum_nonneg fun i _ => by unfold atom;split <;> norm_num
  have hh : 0 ≤ B := sum_nonneg fun i _ => by positivity
  let t := (‖v‖-m)*‖v‖/(B+1)
  have ht : 0 < t := div_pos (mul_pos (sub_pos.mpr hn) (hm.trans_lt hn)) (by linarith)
  have he : t*(B+1) = (‖v‖-m)*‖v‖ := div_mul_cancel₀ _ (by linarith)
  have hu := (h (t • v)).trans (sum_le_sum (s:=univ) fun i _ => force_upper (x i) v ht)
  simp only [sum_add_distrib, ← mul_sum,sum_sub_distrib,← sum_mul,← sum_inner] at hu
  change (∑ i, ‖x i‖) ≤ (∑ i, ‖x i‖)+t*(m*‖v‖-⟪v,v⟫)+t^2*B at hu
  rw [real_inner_self_eq_norm_sq] at hu
  linarith only [sq_pos_of_pos ht,hu,congrArg (fun x => t*x) he]

lemma balance (x : ι → E) (h : ∀ y : E, (∑ i, ‖x i‖) ≤ ∑ i, ‖x i-y‖) :
    ∃ u : ι → E, (∀ i, ‖u i‖ ≤ 1) ∧ (∀ i, ⟪u i,x i⟫=‖x i‖) ∧ ∑ i, u i = 0 := by
  let v := ∑ i, dir (x i)
  let m := ∑ i, atom (x i)
  have hv : ‖v‖ ≤ m := stationary x h
  refine ⟨fun i => dir (x i)-atom (x i) • (m⁻¹ • v),?_,?_,?_⟩
  · intro i
    by_cases hx : x i = 0
    · simpa [hx,dir,atom] using norm_force v hv
    have hx' := (norm_pos_iff.mpr hx).ne'
    simp [atom,hx']
    exact norm_force (x i) le_rfl
  · intro i
    by_cases hx : x i = 0
    · simp [hx]
    have hx' := (norm_pos_iff.mpr hx).ne'
    simp only [atom,if_neg hx',zero_smul,sub_zero,dir,real_inner_smul_left,
      real_inner_self_eq_norm_sq,pow_two,← mul_assoc,inv_mul_cancel₀ hx',one_mul]
  · rw [sum_sub_distrib,← sum_smul]
    change v-m • m⁻¹ • v = 0
    by_cases hm : m = 0
    · have hu := norm_eq_zero.mp (le_antisymm (hv.trans hm.le) (norm_nonneg _))
      simp [hu]
    rw [smul_inv_smul₀ hm,sub_self]

end SteinerMatching
