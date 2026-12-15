import CriticalSlices.Rigid
import FixedSlices.Abundant

/-! The locked space from the critical projection theorem supports the
compact sliced tower from the fixed-direction theorem. -/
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
variable {D : SIFS A E} {d : ℝ} {V : Submodule ℝ E} {X : Set E}

lemma locked_target (hf : D.Full) (hv : D.Stable V)
    (hl : Flat D d V) (hg : Gap D d V) :
    ∀ t : ℝ, 0 < t → ∃ l : Plan D d, ∃ h : l.sys.Stable V, d-t < l.sys.dim ∧
        finrank ℝ V + (l.sys.down V h).rate / l.sys.chi ≤ d+t := by
  obtain ⟨c,hc,hg⟩ := hg
  intro t ht
  obtain ⟨η,hη,hq⟩ := hl (min t (c/2)) (by positivity)
  obtain ⟨l,hd,hw⟩ := hg (min t η) (by positivity)
  rw [sub_lt_comm,lt_min_iff] at hd
  have hh := hq l (sub_lt_comm.mp hd.2)
  have h := (l.stable V).mpr hv
  refine ⟨l,h,sub_lt_comm.mp hd.1,?_⟩
  rw [←l.sys.costV_exact V h (l.p.full_reflect D l.hp l.mark hf) (by
    intro W hs hW
    have h' := hw W ((l.stable _).mp hs) hW.not_ge
    linarith [min_le_right t (c/2)])]
  exact hh.trans (by gcongr;exact min_le_left _ _)

theorem rich (D : SIFS A E) (hf : D.Full) (he : FreeMaps D)
    (hk : IsCompact X) (hn : X.Nonempty) (hx : X = ⋃ a, D.letter a '' X)
    (hd : 0 ≤ d) (hdim : dimH X = ENNReal.ofReal d) (hs : d*D.chi < D.μ.H id) :
    ∃ V, D.Stable V ∧ 1 ≤ finrank ℝ V ∧ Flat D d V ∧ Gap D d V ∧
      (finrank ℝ V:ℝ) ≤ d ∧ Abundant D V d := by
  have ha (a) : Set.MapsTo (D.letter a) X X := by
    intro x h
    exact hx.ge (Set.mem_iUnion.mpr ⟨a,_,h,rfl⟩)
  have near := Paint.near D hk hx.le hdim.ge
  obtain ⟨V,hv,hk',hl,hg⟩ := rigid D d hf he (Plan.cap hf hk hn ha hd hdim.le)
    (perturb D hd hs near)
  have hc := locked_target hf hv hl hg
  refine ⟨V,hv,hk',hl,hg,?_,?_⟩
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
