import FixedSlices.Encoding

/-! Counting colored representatives by Hausdorff covers. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

namespace Paint
open Metric MeasureTheory
variable (D : SIFS A E) {X : Set E} {n : ℕ} {b d K : ℝ}


abbrev Reps (D : SIFS A E) (n : ℕ) :=
  Σ c : Code A E (gap D) n, ↥(choose D (gap D) c)

def tile (K : ℝ) (i : Reps D n) : Set E :=
  closedBall (D.B i.2.val) (D.L i.2.val * K)

lemma cover (hb : ∀ x ∈ X, ‖x‖ + finrank ℝ E ≤ K)
    (hc : X ⊆ ⋃ a, D.letter a '' X) (n : ℕ) :
    X ⊆ ⋃ i : Reps D n, tile D K i := by
  intro x hx
  obtain ⟨w,y,hy,rfl⟩ := Set.mem_iUnion.mp (D.cylinder_cover hc n hx)
  let c := key D (gap D) w
  obtain ⟨hl,_,ht⟩ := chosen D _ c
  obtain ⟨v,hv,hq⟩ := ht w rfl
  have h := equal D _ (show key D (gap D) v = key D (gap D) w from hl _ hv)
  refine Set.mem_iUnion.mpr ⟨⟨c,v,hv⟩,?_⟩
  change D.F w y ∈ closedBall (D.B v) (D.L v*K)
  have he : cellAt (D.L w) (D.B w) = cellAt (D.L w) (D.B v) := by
    simpa only [SIFS.Q,SIFS.P,h,cellAt] using hq.symm
  have hp := cell_bound (D.Lpos w) he
  rw [mem_closedBall,h]
  apply (dist_triangle _ (D.B w) _).trans
  rw [dist_eq_norm,dist_eq_norm,←D.F_zero w,D.F_dist,sub_zero,D.F_zero]
  exact (add_le_add le_rfl hp).trans
    (by rw [←mul_add];exact mul_le_mul_of_nonneg_left (hb _ hy) (D.Lpos _).le)

lemma width (K : ℝ) (i : Reps D n) :
    ediam (tile D K i) ≤ ENNReal.ofReal (D.L i.2.val * (2*K)) := by
  refine ediam_le_of_forall_dist_le fun x hx y hy => ?_
  have h₁ : dist x (D.B i.2.val) ≤ D.L i.2.val * K := mem_closedBall.mp hx
  have h₂ : dist y (D.B i.2.val) ≤ D.L i.2.val * K := mem_closedBall.mp hy
  linarith [dist_triangle_right x y (D.B i.2.val)]

def Few (b : ℝ) := ∀ n : ℕ, 0 < n → ∀ c : Code A E (gap D) n,
    ∀ w ∈ choose D (gap D) c,
    Real.log ((choose D (gap D) c).card) ≤ b * D.ell w

lemma low_cost (hf : Few D b) (hn : 0 < n) (h : b < d) (c : Code A E (gap D) n) :
    (∑ w : ↥(choose D (gap D) c), (D.L w.val)^d)
      ≤ Real.exp (-((d-b)*D.low)*n) := by
  let t := choose D (gap D) c
  by_cases ht : t.Nonempty
  · obtain ⟨x,hx⟩ := ht
    have ht' : 0 < (t.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨x,hx⟩)
    have he : (∑ w : ↥t, D.L w.val ^ d) = (t.card:ℝ)* D.L x ^ d := by
      have hc := (chosen D (gap D) c).1
      have he (w : ↥t) : D.L w.val = D.L x :=
        equal D _ ((hc w.val w.2).trans (hc x hx).symm)
      simp only [he,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    rw [he,Real.rpow_def_of_pos (D.Lpos x),←Real.exp_log ht',←Real.exp_add,Real.exp_le_exp]
    have h' : Real.log t.card ≤ b * (-Real.log (D.L x)) := hf n hn c x hx
    have ha : (n:ℝ)*D.low ≤ -Real.log (D.L x) := D.low_le x
    linarith only [h',mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h.le)]
  · have hi : IsEmpty ↥t := ⟨fun x => ht ⟨x.val,x.2⟩⟩
    change (∑ w : ↥t, D.L w.val ^ d) ≤ _
    rw [Fintype.sum_empty]
    exact (Real.exp_pos _).le

end Paint
end FixedSlices
