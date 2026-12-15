import CriticalSlices.Lock
import FixedSlices.FiniteTarget

/-! Common near-optimal direction and a uniform gap for all other directions. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]


variable (D : SIFS A E) (d : ℝ)

def Flat (V : Space E) :=
  ∀ t : ℝ, 0 < t → ∃ η : ℝ, 0 < η ∧ ∀ i : Plan D d,
    d - η < i.sys.dim → i.sys.costV V ≤ d + t

def Gap (V : Space E) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → ∃ i : Plan D d,
    d-t < i.sys.dim ∧ ∀ W, D.Stable W → ¬ W ≤ V → d + δ < i.sys.costV W

lemma rigid (hf : D.Full) (he : FreeMaps D)
    (cap : ∀ l : Plan D d, l.sys.dim ≤ d)
    (near : ∀ t : ℝ, 0 < t → ∃ l : Plan D d, d-t < l.sys.dim) :
    ∃ V, D.Stable V ∧ 1 ≤ finrank ℝ V ∧ Flat D d V ∧ Gap D d V := by
  obtain ⟨V,hv,hk,h,c,hc,hs⟩ := (Plan.family hf he cap near).universal_kernel
  refine ⟨V,hv,hk,?_,c/2,by positivity,?_⟩
  · intro t ht
    obtain ⟨η,hη,hq⟩ := h t ht
    refine ⟨η,hη,fun i hi => ?_⟩
    have hu : i.sys.costV V ≤ i.sys.costV ⊥ + t := hq i (i.sys.costV_bot.symm ▸ hi :
      d - η < i.sys.costV ⊥)
    rw [i.sys.costV_bot] at hu
    exact hu.trans (by gcongr;exact cap i)
  · intro t ht
    obtain ⟨i,hi,hg⟩ := hs (min t (c/2)) (by positivity)
    change d - min t (c/2) < i.sys.costV ⊥ at hi
    rw [i.sys.costV_bot,sub_lt_comm,lt_min_iff] at hi
    refine ⟨i,sub_lt_comm.mp hi.1,fun W hw hn => ?_⟩
    have hh : i.sys.costV ⊥ + c < i.sys.costV W := hg W hw hn
    rw [i.sys.costV_bot] at hh
    linarith [hi.2]

end FixedSlices
