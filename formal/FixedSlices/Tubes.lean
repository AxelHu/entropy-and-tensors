import FixedSlices.FullSlices

/-! Intersecting a projected ball with a bounded region costs only the missing dimension. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

open MeasureTheory Metric
variable (V : Submodule ℝ E) {R r d : ℝ}


def strips (R r : ℝ) : Finset (Label V) :=
  box (fun i => tag (fun _ => 0) i - (⌈R/r⌉₊ : ℤ)) (fun _ => 2*⌈R/r⌉₊+1)

lemma strip_mem (hr : 0 < r) {z : E} (hz : ‖z‖ ≤ R) :
    cellAt r (V.orthogonalProjection z) ∈ strips V R r := by
  apply box_close
  intro i
  rw [sub_zero]
  apply (coord_bound _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_eq_div]
  exact (div_le_div_of_nonneg_right ((V.norm_orthogonalProjection_apply_le z).trans hz)
    hr.le).trans (Nat.le_ceil _)

omit [FiniteDimensional ℝ E] in
lemma strip_card (hR : 0 ≤ R) (hr : 0 < r) (hs : r ≤ 1) :
    ((strips V R r).card:ℝ)*r^(finrank ℝ V) ≤ (2*R+3)^(finrank ℝ V) := by
  have hh : ((strips V R r).card:ℝ) ≤ (2*(⌈R/r⌉₊:ℝ)+1)^(finrank ℝ V) := by
    simpa only [prod_const,card_univ,Axes,Fintype.card_fin,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_one] using box_card
      (I:=Axes V) (fun i => tag (fun _ => 0) i - (⌈R/r⌉₊:ℤ)) (fun _ => 2*⌈R/r⌉₊+1)
  apply (mul_le_mul_of_nonneg_right hh (pow_nonneg hr.le _)).trans
  rw [←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have ht := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hR hr.le)) hr
  rw [add_mul,div_mul_cancel₀ _ hr.ne'] at ht
  linarith

lemma strip_bound (hr : 0 < r) {x y z : E} (hx : shadow V x ∈ ball z r)
    (hy : shadow V y ∈ ball z r)
    (h : cellAt r (V.orthogonalProjection x) = cellAt r (V.orthogonalProjection y)) :
    dist x y ≤ ((finrank ℝ V:ℝ)+2)*r := by
  have he := cell_bound hr h
  have hl : ‖V.starProjection x - V.starProjection y‖ ≤ r * (finrank ℝ V:ℝ) := he
  have hz : ‖shadow V x - shadow V y‖ ≤ 2*r := by
    rw [←dist_eq_norm]
    linarith [dist_triangle_right (shadow V x) (shadow V y) z,
      mem_ball.mp hx,mem_ball.mp hy]
  rw [dist_eq_norm,←split_shadow V (x-y),map_sub,map_sub]
  exact (norm_add_le _ _).trans (by linarith)

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → E)

lemma lower_shadow (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R)
    (h : ∀ a : ℝ, 0 < a → a < d → Thin μ f a) :
    ENNReal.ofReal (d-finrank ℝ V) ≤ dimH (shadow V '' Set.range f) := by
  refine dist_lower μ (fun x => shadow V (f x)) (fun x =>
    Set.mem_image_of_mem _ (Set.mem_range_self x)) ?_
  intro b hb hd
  let k := finrank ℝ V
  let a := b + k
  obtain ⟨L,hL,ht⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h a
    (by unfold a;positivity) (lt_sub_iff_add_lt.mp hd))
  let c := (k:ℝ)+2
  have hc : 0 < c := by unfold c;positivity
  refine ⟨(2*R+3)^k * c^a,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min (div_pos hL hc) one_pos)] with r hr z
  have hp := hr.1
  let T (i : Label V) := {x | shadow V (f x) ∈ ball z r ∧ cellAt r (V.orthogonalProjection (f x)) = i}
  have hs : (fun x => shadow V (f x)) ⁻¹' ball z r ⊆ ⋃ i ∈ strips V R r, T i :=
    fun x hx => Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨strip_mem V hp (hf x),hx,rfl⟩⟩
  have hm : c*r ∈ Set.Ioo 0 L :=
    ⟨mul_pos hc hp,by rw [mul_comm];exact (lt_div_iff₀ hc).mp (hr.2.trans_le (min_le_left _ _))⟩
  have hu (i : Label V) : μ.real (T i) ≤ (c*r)^a :=
    ht hm _ (fun _ hx _ hy => strip_bound V hp hx.1 hy.1 (hx.2.trans hy.2.symm))
  refine (measureReal_mono hs (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le (μ:=μ) (strips V R r) T).trans
    ((sum_le_sum (fun i _ => hu i)).trans ?_))
  rw [sum_const,nsmul_eq_mul,Real.mul_rpow hc.le hp.le]
  have hx : r^a = r^b*r^k := by rw [show a = b+k from rfl,Real.rpow_add hp,Real.rpow_natCast]
  have hn := strip_card V hR hp (hr.2.le.trans (min_le_right _ _))
  rw [hx]
  calc
    _ = ((strips V R r).card*r^k) * (c^a*r^b) := by ring
    _ ≤ (2*R+3)^k * (c^a*r^b) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by ring

end FixedSlices
