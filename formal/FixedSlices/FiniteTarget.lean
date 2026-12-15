import FixedSlices.Contact

/-! Fixed invariant direction with exact quotient entropy arbitrarily close to the rank deficit. -/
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
namespace Plan
variable (i j : Plan D d)

def family (hf : D.Full) (he : FreeMaps D)
    (cap : ∀ l : Plan D d, l.sys.dim ≤ d)
    (near : ∀ t : ℝ, 0 < t → ∃ l : Plan D d, d-t < l.sys.dim) :
    Prices (Plan D d) E where
  D := d
  ok := D.Stable
  q l V := l.sys.costV V
  upper l := by rw [l.sys.costV_bot];exact cap _
  lower l V hv := by rw [l.sys.costV_bot];exact l.sys.costV_le _ ((l.stable _).mpr hv)
  near t ht := by simpa only [SIFS.costV_bot] using near t ht
  live l := l.live hf he (cap _)
  join := fun l => l.join
  midpoint := fun _ _ _ _ _ hh l m => l.midpoint m cap hh

theorem exact_target (hf : D.Full) (he : FreeMaps D)
    (cap : ∀ l : Plan D d, l.sys.dim ≤ d)
    (near : ∀ t : ℝ, 0 < t → ∃ l : Plan D d, d-t < l.sys.dim) :
    ∃ V, D.Stable V ∧ 1 ≤ finrank ℝ V ∧ ∀ t : ℝ, 0 < t → ∃ l : Plan D d,
      ∃ h : l.sys.Stable V, d-t < l.sys.dim ∧
        finrank ℝ V + (l.sys.down V h).rate / l.sys.chi ≤ d+t := by
  obtain ⟨V,hv,hk,hh⟩ := (family hf he cap near).fixed_kernel
  refine ⟨V,hv,hk,fun t ht => ?_⟩
  obtain ⟨l,hd,hq,hm⟩ := hh t ht
  change d - t < l.sys.costV ⊥ at hd
  change l.sys.costV V ≤ l.sys.costV ⊥ + t at hq
  rw [l.sys.costV_bot] at hd hq
  have h := (l.stable V).mpr hv
  refine ⟨l,h,hd,?_⟩
  rw [←l.sys.costV_exact V h (l.p.full_reflect D l.hp l.mark hf)
    (fun W hw hW => hm W ((l.stable _).mp hw) hW)]
  exact hq.trans (add_le_add (cap l) le_rfl)

end Plan
end FixedSlices
