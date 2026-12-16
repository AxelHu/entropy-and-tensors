import PeakPressure.Variational

/-! The two scalar pressure roots determine the variational bound whenever the strip ceiling holds. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

variable {a b : ι → ℝ} {s t d : ℝ}

theorem front_strict (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (h : s < t) (i : ι) : front a b s i < front a b t i := by
  unfold front
  split <;> split
  · nlinarith [ha i]
  · linarith
  · rename_i h1 h2
    have t₁ := mul_nonneg (sub_nonneg.mpr h2) (ha i).le
    have t₂ := mul_pos (sub_pos.mpr (lt_of_not_ge h1)) (hb i)
    nlinarith
  · nlinarith [hb i]

theorem back_strict (a : ι → ℝ) (d : ℝ) (hb : ∀ i, 0 < b i)
    (h : s < t) (i : ι) : back a b s d i < back a b t d i := by
  unfold back
  nlinarith [hb i]

variable [Fintype ι] [Nonempty ι]

theorem price_test {P : ℝ → ι → ℝ} (hp : ∀ ⦃s t : ℝ⦄, s < t → ∀ i, P s i < P t i)
    (hr : ∑ i, dy (-P s i) = 1) :
    ∑ i, dy (-P t i) ≤ 1 ↔ s ≤ t := by
  have hf : StrictAnti (fun x => ∑ i, dy (-P x i)) := by
    intro u v h
    exact sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg (hp h i))
  rw [← hr]
  exact hf.le_iff_ge

theorem roots {s₁ s₂ : ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hr : ∑ i, dy (-front a b s₁ i) = 1)
    (hq : ∑ i, dy (-back a b s₂ d i) = 1) :
    (∑ i, dy (-front a b s i) ≤ 1) ∧ (∑ i, dy (-back a b s d i) ≤ 1)
      ↔ max s₁ s₂ ≤ s := by
  rw [max_le_iff, price_test (P:=front a b) (fun _ _ h => front_strict ha hb h) hr,
    price_test (P:=fun t => back a b t d) (fun _ _ h => back_strict a d hb h) hq]

theorem roots_bound {s₁ s₂ : ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hr : ∑ i, dy (-front a b s₁ i) = 1)
    (hq : ∑ i, dy (-back a b s₂ d i) = 1) (p : Law ι) :
    score (p.avg a) (p.avg b) p.entropy d ≤ max s₁ s₂ := by
  have h := (roots ha hb hr hq).mpr (le_refl _)
  exact charge_bound hb h.1 h.2 p

theorem variational_roots {s₁ s₂ : ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hd : 0 ≤ d) (hr : ∑ i, dy (-front a b s₁ i) = 1)
    (hq : ∑ i, dy (-back a b s₂ d i) = 1)
    (hstrip : ∀ p : Law ι, score (p.avg a) (p.avg b) p.entropy d ≤ 1+d) :
    (∀ p : Law ι, score (p.avg a) (p.avg b) p.entropy d ≤ s) ↔ max s₁ s₂ ≤ s := by
  refine ⟨fun h => ?_, fun h p => (roots_bound ha hb hr hq p).trans h⟩
  have hmin : ∀ p : Law ι, score (p.avg a) (p.avg b) p.entropy d ≤ min s (1+d) :=
    fun p => le_min (h p) (hstrip p)
  exact ((roots ha hb hr hq).mp ((variational hb hd (min_le_right _ _)).mp hmin)).trans
    (min_le_left _ _)

end PeakPressure
