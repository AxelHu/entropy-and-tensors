import CriticalSlices.Classify
import CriticalSlices.Carrier

/-! The bad-event limsup has a strict dimension deficit, whereas outside
it, the projected words admit a cover at the minimal rate. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

namespace Stripe
open MeasureTheory
variable {D : SIFS A E} {X : Set E} {V : Space E} {d ε : ℝ}

lemma bad_small (h : Flat D d V) (hv : D.Stable V) (hd : 0 < d)
    (hs : d*D.chi < D.μ.H id) (hk : IsCompact X) (hε : 0 < ε) :
    dimH (repeats D (bad D V ε) X) < ENNReal.ofReal d := by
  obtain ⟨u,hu,hb⟩ := bad_quota h hv hd.le hs hε
  let v := min d u / 2
  have hv : 0 < v := by unfold v; positivity
  have hv' : v ≤ d := by unfold v;linarith only [min_le_left d u,hd]
  have ht : d-u < d-v := by unfold v;linarith only [min_le_right d u,hu]
  have hm := upper D V ⊥ _ hk hb (sub_nonneg.mpr hv') ht
  have he : (shadow (⊥ : Space E)) = ContinuousLinearMap.id ℝ E := by
    ext x;exact shadow_bot x
  rw [he] at hm
  change dimH (id '' repeats D (bad D V ε) X) ≤ _ at hm
  rw [Set.image_id] at hm
  exact hm.trans_lt (ENNReal.ofReal_lt_ofReal_iff hd |>.mpr (by linarith))

lemma good_large (hx : X = ⋃ a, D.letter a '' X) :
    X \ repeats D (bad D V ε) X ⊆ repeats D (good D V ε) X := by
  rintro x ⟨hx',hn⟩
  change ¬ ∃ᶠ n : ℕ in atTop, ∃ w : W A n, bad D V ε n w ∧ ∃ y ∈ X, D.F w y = x at hn
  apply Eventually.frequently
  filter_upwards [not_frequently.mp hn] with n h
  obtain ⟨w,y,hy,e⟩ := Set.mem_iUnion.mp (D.cylinder_cover hx.le n hx')
  exact ⟨w,(Bool.not_eq_true _).mp (fun he => h ⟨w,he,y,hy,e⟩),y,hy,e⟩

lemma good_upper (hk : IsCompact X) (hn : X.Nonempty)
    (hx : X = ⋃ a, D.letter a '' X) (hd : 0 ≤ d)
    (he : dimH X ≤ ENNReal.ofReal d) (hV : (finrank ℝ V : ℝ) ≤ d) (hε : 0 < ε) :
    dimH (shadow V '' (X \ repeats D (bad D V ε) X)) ≤
      ENNReal.ofReal (d-finrank ℝ V+2*ε) := by
  have ha (a) : Set.MapsTo (D.letter a) X X :=
    fun x h => hx.ge (Set.mem_iUnion.mpr ⟨a,_,h,rfl⟩)
  refine (dimH_mono (Set.image_mono (good_large hx))).trans ?_
  exact upper D V V _ hk (good_quota hk hn ha hd he V ε) (by linarith) (by linarith)

end Stripe
end FixedSlices
