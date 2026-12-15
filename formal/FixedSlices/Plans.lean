import FixedSlices.Mixture
import FixedSlices.Exact
import FixedSlices.Kernel

/-! Admissible block plans. Their pressure surplus forces a nonzero saturated direction. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {D : SIFS A E} {d : ℝ}

structure Plan (D : SIFS A E) (d : ℝ) where
  Alph : Type u
  [ft : Fintype Alph]
  p : Block A Alph
  hp : p.RealCode
  mark : p.Marked
  gain : d * p.dur D < p.credit

attribute [instance] Plan.ft

namespace Plan
variable (i : Plan D d)

abbrev sys := i.p.sys D i.hp

omit [FiniteDimensional ℝ E] in
lemma time_pos : 0 < i.p.dur D := i.sys.chi_pos

lemma stable (V : Submodule ℝ E) : i.sys.Stable V ↔ D.Stable V :=
  ⟨i.p.stable_reflect D i.hp i.mark V,i.p.stable_forward D i.hp V⟩

lemma live (hf : D.Full) (he : FreeMaps D) (hc : i.sys.dim ≤ d) :
    ∃ V, D.Stable V ∧ 1 ≤ finrank ℝ V ∧ i.sys.costV V ≤ i.sys.costV ⊥ := by
  have hh : i.sys.dim < i.sys.rate / i.sys.chi := by
    apply hc.trans_lt
    rw [lt_div_iff₀ i.sys.chi_pos]
    exact i.gain.trans_le (i.p.credit_rate D i.hp he)
  obtain ⟨V,hs,hk,hq⟩ := i.sys.costV_live (i.p.full_reflect D i.hp i.mark hf) hh
  exact ⟨V,(i.stable V).mp hs,hk,by rwa [i.sys.costV_bot]⟩

lemma join (V W : Submodule ℝ E) (hv : D.Stable V) (hw : D.Stable W) :
    D.Stable (V ⊔ W) ∧ i.sys.costV (V ⊔ W) + i.sys.costV ⊥ ≤
      i.sys.costV V + i.sys.costV W := by
  exact ⟨D.stable_sup V W hv hw,by rw [i.sys.costV_bot];exact i.sys.costV_submod V W ((i.stable V).mpr hv) ((i.stable W).mpr hw)⟩

end Plan
end FixedSlices
