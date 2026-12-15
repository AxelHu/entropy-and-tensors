import FixedSlices.Enough
import FixedSlices.Near

/-! A single invariant direction works at all accuracies. -/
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
variable (D : SIFS A E) {X : Set E} {d : ℝ}

def Abundant (V : Submodule ℝ E) (d : ℝ) :=
  ∀ t : ℝ, 0 < t → ∃ (B : Type u) (_ : Fintype B) (p : Pack D B),
      1 ≤ p.length ∧ p.Wide V d t

theorem abundant (hf : D.Full) (he : FreeMaps D)
    (hk : IsCompact X) (hn : X.Nonempty) (hx : X = ⋃ a, D.letter a '' X)
    (hd : 0 ≤ d) (hdim : dimH X = ENNReal.ofReal d) (hs : d*D.chi < D.μ.H id) :
    ∃ V, D.Stable V ∧ 1 ≤ finrank ℝ V ∧ (finrank ℝ V:ℝ) ≤ d ∧ Abundant D V d := by
  have ha (a) : Set.MapsTo (D.letter a) X X := by
    intro x h
    exact hx.ge (Set.mem_iUnion.mpr ⟨a,_,h,rfl⟩)
  have near := Paint.near D hk hx.le hdim.ge
  obtain ⟨V,hv,hk',hc⟩ := Plan.exact_target hf he (Plan.cap hf hk hn ha hd hdim.le)
    (perturb D hd hs near)
  refine ⟨V,hv,hk',?_,?_⟩
  · by_contra! h
    obtain ⟨l,hl,_,hq⟩ := hc _ (half_pos (sub_pos.mpr h))
    have hn' := (l.sys.down V hl).s_nn.trans (l.sys.down V hl).s_exact
    linarith only [h,hq,div_nonneg hn' l.sys.chi_pos.le]
  intro t ht
  obtain ⟨l,hl,h₁,h₂⟩ := hc (t/8) (by positivity)
  obtain ⟨n,hp,hm,hh⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((small_fixed 1 l.sys.low_pos).and (Encoding.enough hl (gap D) ht h₁ h₂))).exists
  obtain ⟨B,ft,p,ht',hw⟩ := Encoding.extract hl (Encoding.multi D l.p l.hp n)
    hp hk hn ha hd hdim.le hv hh
  rw [mul_comm] at hm
  exact ⟨B,ft,p,hm.le.trans ht',hw⟩

end FixedSlices
