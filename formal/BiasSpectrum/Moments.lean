import BiasSpectrum.Statistic

/-! Fourier power averages. The first two are the zero probability
and the probability that two independent evaluations coincide. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped BigOperators Classical
open scoped Ordinal

variable {κ A : Type} [DecidableEq κ] [Fintype κ] [AddCommGroup A]
  {N : ℕ} [NeZero N]


variable [Fintype A] {m d : ℕ}

def moment (m : ℕ) (μ : Law A) : ℝ := 𝔼 χ, ‖μ χ‖ ^ m

theorem moment_strict (hm : 0 < m) : StrictStatistic (moment (A:=A) m) := by
  have hc : Continuous (moment (A:=A) m) := by
    unfold moment
    simp only [Fintype.expect_eq_sum_div_card]
    apply Continuous.div_const
    apply continuous_finset_sum
    intro χ _
    exact (continuous_apply χ).norm.pow _
  refine ⟨hc,fun μ ν h => Finset.expect_le_expect
    (fun χ _ => pow_le_pow_left₀ (norm_nonneg _) (h χ) _),?_⟩
  intro μ ν h e χ
  by_contra! hlt
  apply (show ¬moment m μ < moment m ν from e.not_lt)
  unfold moment
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  apply div_lt_div_of_pos_right _ (by positivity)
  exact Finset.sum_lt_sum (fun ψ _ => pow_le_pow_left₀ (norm_nonneg _) (h ψ) _)
    ⟨χ,Finset.mem_univ _,pow_lt_pow_left₀ hlt (norm_nonneg _) hm.ne'⟩

lemma moment_independent (hm : 0 < m) :
    moment m (independent (U:=A)) = (Fintype.card A:ℝ)⁻¹ := by
  have h : ∀ χ : AddChar A ℂ, ‖independent χ‖ ^ m = if χ = 0 then (1:ℝ) else 0 := by
    intro χ
    by_cases he : χ = 0 <;> simp [independent_apply,he,hm.ne']
  unfold moment
  simp only [h,Fintype.expect_eq_sum_div_card]
  simp [AddChar.card_eq]

lemma zero_fourier {X : Type} [Fintype X] (f : X → A) :
    (𝔼 χ, law f χ) = 𝔼 x, if f x = 0 then (1:ℂ) else 0 := by
  unfold law mean
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun _ _ => AddChar.expect_apply_eq_ite _

variable {X : κ → Type} [∀ i, AddCommGroup (X i)] [∀ i, Fintype (X i)]
  {f : (∀ i, X i) → A} [Nonempty κ]

lemma moment_fourier (hf : ∀ i, LinearAt (input i) f) (m : ℕ) :
    (moment m (law f) : ℂ) = 𝔼 χ, (law f χ)^m := by
  obtain ⟨i⟩ := (inferInstance : Nonempty κ)
  have he : ∀ χ, law f χ = (‖law f χ‖ : ℂ) := mean_eq_bias (input_switch i) (hf i)
  unfold moment
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  push_cast
  congr 1
  exact Finset.sum_congr rfl (fun χ _ => congrArg (fun z : ℂ => z^m) (he χ).symm)

lemma moment_one (hf : ∀ i, LinearAt (input i) f) :
    (moment 1 (law f) : ℂ) = 𝔼 x, if f x = 0 then (1:ℂ) else 0 := by
  exact (moment_fourier hf 1).trans (by simpa only [pow_one] using zero_fourier f)

omit [Fintype A] in
lemma law_neg (hf : ∀ i, LinearAt (input i) f) : law (fun x => -f x) = law f := by
  obtain ⟨i⟩ := (inferInstance : Nonempty κ)
  funext χ
  change mean (-χ) f = mean χ f
  have he : ∀ x, fiber (hf i) (-χ) x = -fiber (hf i) χ x := by
    intro x;ext y
    simp only [fiber_apply,AddChar.neg_apply']
  rw [mean_fiber (input_switch i) (hf i),mean_fiber (input_switch i) (hf i)]
  simp only [he,neg_eq_zero]

lemma moment_two (hf : ∀ i, LinearAt (input i) f) :
    (moment 2 (law f) : ℂ) = 𝔼 z : (∀ i, X i) × (∀ i, X i),
      if f z.1 = f z.2 then (1:ℂ) else 0 := by
  rw [moment_fourier hf]
  have he := zero_fourier (fun z : (∀ i, X i) × (∀ i, X i) => f z.1 + -f z.2)
  have hh := law_product f (fun x => -f x)
  rw [law_neg hf] at hh
  simp only [pow_two]
  simp only [hh,Pi.mul_apply] at he
  simpa only [←sub_eq_add_neg,sub_eq_zero] using he

theorem moment_last (h : FieldInverse κ) (hk : Fintype.card κ = d+2) (hm : 0 < m) :
    stage (closure (moment m '' genuine κ A)) (ω^(d:Rank)*(primeLength (Nat.card A) : Rank)) =
      {(Fintype.card A:ℝ)⁻¹} := by
  rw [statistic_last h hk (moment_strict hm),moment_independent hm]

#print axioms moment_one
#print axioms moment_two
#print axioms moment_last

end
end BiasSpectrum
