import CriticalSlices.Threshold

/-! One carrier reaches the exact projected dimension. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

open MeasureTheory

variable {D : SIFS A E} {X Y : Set E} {V : Space E} {d : ℝ}

lemma Flat.minimal (h : Flat D d V) (hv : D.Stable V) (hd : 0 < d)
    (hs : d*D.chi < D.μ.H id) (hk : IsCompact X) (hn : X.Nonempty)
    (hx : X = ⋃ a, D.letter a '' X) (he : dimH X ≤ ENNReal.ofReal d)
    (hV : (finrank ℝ V : ℝ) ≤ d) :
    ∃ Y ⊆ X, Carrier X d Y ∧ dimH (shadow V '' Y) ≤ ENNReal.ofReal (d-finrank ℝ V) := by
  let ε (i : ℕ) := 1/((i:ℝ)+1)
  have hp (i) : 0 < ε i := by unfold ε;positivity
  let Z (i) := Stripe.repeats D (Stripe.bad D V (ε i)) X
  let Y := X \ ⋃ i, Z i
  refine ⟨Y,Set.diff_subset,⟨Z,fun i => Stripe.bad_small h hv hd hs hk (hp i),?_⟩,?_⟩
  · intro x hx
    by_cases hx' : x ∈ ⋃ i, Z i
    · exact Or.inr hx'
    · exact Or.inl ⟨hx,hx'⟩
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm := ENNReal.tendsto_ofReal ((ht.const_mul 2).const_add (d-finrank ℝ V))
  rw [mul_zero,add_zero] at hm
  apply ge_of_tendsto hm
  filter_upwards with i
  have hsub : Y ⊆ X \ Z i :=
    fun x hx => ⟨hx.1,fun hh => hx.2 (Set.mem_iUnion.mpr ⟨i,hh⟩)⟩
  exact (dimH_mono (Set.image_mono hsub)).trans (Stripe.good_upper hk hn hx hd.le he hV (hp i))

lemma Carrier.full (hy : Carrier X d Y) (s : Tower D V d) (hi : s.core ⊆ X) : ENNReal.ofReal d ≤ dimH Y := by
  letI : ∀ i, MeasurableSpace (s.alph i) := fun _ => ⊤
  letI : ∀ i, MeasurableSingletonClass (s.alph i) := fun _ => ⟨fun _ => trivial⟩
  have ht := stream_thin s.alph s.time s.size s.code s.recover
  have he := hy.survives (stream s.alph) s.code (fun x => hi (Set.mem_range_self x)) ht
  exact lower_positive _ _ he ht

end FixedSlices
