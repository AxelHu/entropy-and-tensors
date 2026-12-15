import StarRatio.Configurations
import StarRatio.Selector

/-! Sharpness with no repeated input points. -/
open MeasureTheory Metric Module Filter Topology Finset
open scoped RealInnerProductSpace
noncomputable section
namespace StarRatio
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
set_option maxHeartbeats 950000

omit [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [Nontrivial E] in
lemma separate {n : ℕ} (u : Fin n → Shell E) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Fin n → E, Function.Injective x ∧
      (∀ j, ‖x j-(u j:E)‖ ≤ ε) ∧ (∀ j, 1 ≤ ‖x j‖ ∧ ‖x j‖ ≤ 1+ε) := by
  let a := fun j : Fin n => ε/(n+1) * (j.val:ℝ)
  let x := fun j => (1+a j) • (u j:E)
  have ha (j) : 0 ≤ a j := by unfold a;positivity
  have hb (j) : a j ≤ ε := by
    unfold a
    have hh : (j.val:ℝ) < n := by exact_mod_cast j.isLt
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) hε.le
  have hn (j) : ‖x j‖=1+a j := by
    unfold x
    rw [norm_smul,norm_shell,mul_one,Real.norm_of_nonneg (add_nonneg zero_le_one (ha j))]
  refine ⟨x,?_,?_,fun j => by rw [hn];constructor <;> linarith [ha j,hb j]⟩
  · intro i j hij
    have h := congrArg norm hij
    rw [hn,hn,add_right_inj] at h
    have he : (i.val:ℝ)=j.val := mul_left_cancel₀ (by positivity : ε/(n+1)≠0) h
    exact Fin.ext (by exact_mod_cast he)
  · intro j
    simp only [x,add_smul,one_smul,add_sub_cancel_left,norm_smul,norm_shell,
      mul_one,Real.norm_of_nonneg (ha j)]
    exact hb j

variable (E)

theorem star_lower (hd : 3 ≤ finrank ℝ E) {c : ℝ} (hc : c < chord E) :
    ∃ n : ℕ, 1 < n ∧ ∃ x : Fin n → E, Function.Injective x ∧
      0 < ∑ j, ‖x j‖ ∧ ∀ i, c*(∑ j, ‖x j‖) < ∑ j, ‖x j-x i‖ := by
  let a := max c 0
  have ha : a < chord E := max_lt hc (by linarith [chord_one E hd])
  have hp : 0 ≤ a := le_max_right _ _
  have hcp : c ≤ a := le_max_left _ _
  let ε := (chord E-a)/(2*(a+2))
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have ht : (a+2)*ε = (chord E-a)/2 := by
    unfold ε;field_simp
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (2*chord E/(chord E-a)))
  have h1 : 1 < n := by exact_mod_cast (max_lt_iff.mp hn).1
  have h2 := (div_lt_iff₀ (by linarith : 0 < chord E-a)).mp (max_lt_iff.mp hn).2
  obtain ⟨u,hu⟩ := sphere_lower E (Fin n)
  obtain ⟨x,hx,hclose,hsize⟩ := separate u hε
  have hs : 0 < ∑ j, ‖x j‖ := by
    haveI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
    exact sum_pos (fun j _ => lt_of_lt_of_le zero_lt_one (hsize j).1) univ_nonempty
  refine ⟨n,h1,x,hx,hs,fun i => ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left
    (sum_le_sum (s:=univ) fun j _ => (hsize j).2) hp
  have hh (j) : ‖(u j:E)-(u i:E)‖ ≤ ‖x j-x i‖ + 2*ε := by
    rw [← dist_eq_norm,←dist_eq_norm]
    have p := hclose j
    have q := hclose i
    rw [norm_sub_rev,←dist_eq_norm] at p
    rw [←dist_eq_norm] at q
    linarith [dist_triangle (u j:E) (x j) (u i:E),dist_triangle (x j) (x i) (u i:E)]
  have h₃ := (hu i).trans (sum_le_sum (s:=univ) fun j _ => hh j)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib] at h₁ h₃
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hcp hs.le)
    (by linarith only [h₁,h2,h₃,congrArg (fun t => (n:ℝ)*t) ht])

end StarRatio
