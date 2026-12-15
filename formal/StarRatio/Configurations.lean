import StarRatio.Mean

/-! Extremal finite configurations from the one-point replacement principle. -/
open MeasureTheory Metric Module Filter Topology Finset
open scoped RealInnerProductSpace
noncomputable section
namespace StarRatio
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
set_option maxHeartbeats 950000
variable {ι : Type*} [Fintype ι]

def energy (u : ι → Shell E) := ∑ i, ∑ j, ‖(u j:E)-(u i:E)‖

omit [MeasurableSpace E] [BorelSpace E] in
variable (E) in
lemma exists_maximizer (ι : Type*) [Fintype ι] :
    ∃ u : ι → Shell E, ∀ v : ι → Shell E, energy v ≤ energy u := by
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMaxOn
    (show (Set.univ : Set (ι → Shell E)).Nonempty from ⟨fun _ => pole E,Set.mem_univ _⟩)
    (show Continuous (energy (E:=E) (ι:=ι)) from
      continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        (((continuous_apply j).subtype_val).sub ((continuous_apply i).subtype_val)).norm).continuousOn
  exact ⟨u,fun v => hu (Set.mem_univ v)⟩

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
lemma replace_one [DecidableEq ι] {u : ι → Shell E} (hu : ∀ v : ι → Shell E, energy v ≤ energy u)
    (k : ι) (p : Shell E) :
    ∑ j ∈ univ.erase k, ‖(u j:E)-(p:E)‖ ≤ ∑ j, ‖(u j:E)-(u k:E)‖ := by
  let v := Function.update u k p
  let d := fun i j => ‖(v j:E)-(v i:E)‖-‖(u j:E)-(u i:E)‖
  have hd (i j) : d i j = (if i=k then d k j else 0) + if j=k then d k i else 0 := by
    by_cases hi : i=k
    · subst i
      by_cases hj : j=k
      · subst j;simp [d]
      · simp [hj]
    by_cases hj : j=k
    · subst j
      simp only [hi,↓reduceIte,zero_add,d]
      rw [norm_sub_rev (v k:E), norm_sub_rev (u k:E)]
    simp [hi,hj,d,v,Function.update_of_ne]
  have h₁ : (∑ i, ∑ j, d i j) ≤ 0 := by
    simp only [d,sum_sub_distrib]
    exact sub_nonpos.mpr (hu v)
  have h₂ : (∑ i, ∑ j, d i j) = (∑ j, d k j) + ∑ j, d k j := by
    calc
      _ = ∑ i, ∑ j, ((if i=k then d k j else 0) + if j=k then d k i else 0) :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => hd i j
      _ = _ := by simp [sum_add_distrib]
  rw [h₂] at h₁
  have h₃ : (∑ j, d k j) ≤ 0 := by linarith
  simp only [d,sum_sub_distrib,sub_nonpos] at h₃
  convert h₃ using 1
  rw [← add_sum_erase univ _ (mem_univ k)]
  simp only [sub_self,norm_zero,zero_add]
  apply sum_congr rfl
  intro j hj
  simp [v,Function.update_of_ne (mem_erase.mp hj).1]

variable (E) in
lemma sphere_lower (ι : Type*) [Fintype ι] :
    ∃ u : ι → Shell E, ∀ k, ((Fintype.card ι:ℝ)-1) * chord E ≤
      ∑ j, ‖(u j:E)-(u k:E)‖ := by
  classical
  obtain ⟨u,hu⟩ := exists_maximizer E ι
  refine ⟨u, fun k => ?_⟩
  have hi (j : ι) (_ : j ∈ univ.erase k) :
      Integrable (fun x : Shell E => ‖(u j:E)-(x:E)‖) (uniform E) :=
    avg_int (continuous_const.sub continuous_subtype_val).norm
  have h := integral_mono (integrable_finset_sum _ hi)
    (integrable_const _) (show (fun p : Shell E => ∑ j ∈ univ.erase k, ‖(u j:E)-(p:E)‖)
      ≤ fun _ => ∑ j, ‖(u j:E)-(u k:E)‖ from replace_one hu k)
  rw [integral_finset_sum _ hi,integral_const] at h
  haveI : Nonempty ι := ⟨k⟩
  simp only [chord_average,sum_const,card_erase_of_mem (mem_univ k),card_univ,
    nsmul_eq_mul,Nat.cast_sub (Fintype.card_pos (α:=ι)),Nat.cast_one,
    probReal_univ,one_smul] at h
  exact h

end StarRatio
