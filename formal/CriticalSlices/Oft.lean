import FixedSlices.Near

/-! Hausdorff bound for exponentially cheap covers on infinitely many levels. -/
noncomputable section
namespace FixedSlices
open Filter Topology Finset Metric MeasureTheory
open scoped Classical

lemma oft_bound {E : Type*} [MetricSpace E] {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (t : ∀ n, I n → Set E) {S : Set E} {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ x ∈ S, ∃ᶠ n in atTop, ∃ i, x ∈ t n i)
    {r : ℕ → ENNReal} (hr : Tendsto r atTop (𝓝 0)) (hm : Antitone r)
    (ht : ∀ n i, ediam (t n i) ≤ r n)
    {C ρ : ENNReal} (hC : C ≠ ⊤) (hρ : ρ < 1)
    (hs : ∀ᶠ n in atTop, (∑ i, ediam (t n i) ^ a) ≤ ρ^n*C) :
    dimH S ≤ ENNReal.ofReal a := by
  rw [ENNReal.ofReal_eq_coe_nnreal ha]
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let J (n : ℕ) := Σ m, I (n+m)
  let w (n : ℕ) (i : J n) := t (n+i.1) i.2
  have hw (n : ℕ) : S ⊆ ⋃ i, w n i := by
    intro x hx
    obtain ⟨m,⟨i,hi⟩,he⟩ := ((h x hx).and_eventually (eventually_ge_atTop n)).exists
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le he
    exact Set.mem_iUnion.mpr ⟨⟨u,i⟩,hi⟩
  apply dimH_le_of_hausdorffMeasure_ne_top
  have hp : (1-ρ)⁻¹ * C ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hρ).ne') hC
  refine ne_top_of_le_ne_top hp ?_
  refine (Measure.hausdorffMeasure_le_liminf_tsum (ι:=J) a S r hr w
    (Eventually.of_forall fun n i => (ht _ _).trans (hm (Nat.le_add_right n i.1)))
    (Eventually.of_forall hw)).trans ?_
  refine liminf_le_of_frequently_le ?_
  apply Eventually.frequently
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  filter_upwards [eventually_ge_atTop N] with n hn
  have e := ENNReal.tsum_sigma (fun (m : ℕ) (i : I (n+m)) => ediam (t (n+m) i) ^ a)
  refine e.le.trans ?_
  rw [←ENNReal.tsum_geometric,←ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro m
  rw [tsum_fintype]
  refine (hN (n+m) (hn.trans (Nat.le_add_right _ _))).trans ?_
  rw [pow_add]
  exact mul_le_mul_left (mul_le_of_le_one_left' (pow_le_one₀ bot_le hρ.le)) _

end FixedSlices
