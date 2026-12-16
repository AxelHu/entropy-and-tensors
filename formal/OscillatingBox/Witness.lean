import OscillatingBox.Ends
import OscillatingBox.Identification

/-! The planar counterexample and the strongly separated three-dimensional one. -/
noncomputable section
namespace OscillatingBox
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

def attracts {E : Type*} [MetricSpace E] (f : Letter → E → E) (K : Set E) : Prop :=
  K.Nonempty ∧ IsCompact K ∧ K = ⋃ i, f i '' K

def sole {E : Type*} [MetricSpace E] (f : Letter → E → E) (K : Set E) : Prop :=
  attracts f K ∧ ∀ L, attracts f L → L = K

lemma Fixed.sole {E : Type*} [MetricSpace E] {f : Letter → E → E} {K : Set E}
    (h : Fixed f K) (hc : ∀ i x y, dist (f i x) (f i y) ≤ dist x y / 2) :
    OscillatingBox.sole f K :=
  ⟨⟨h.nonempty,h.compact,h.inv⟩,fun _ h' =>
    (h.unique ⟨h'.1,h'.2.1,h'.2.2⟩ hc).symm⟩

def finiteCounts {E : Type*} [MetricSpace E] (K : Set E) : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < externalCoveringNumber ε.toNNReal K ∧
    externalCoveringNumber ε.toNNReal K ≠ ⊤

lemma Regular.finiteCounts {E : Type*} [MetricSpace E] {K : Set E}
    (h : Regular K) : finiteCounts K := by
  intro ε hε
  obtain ⟨m,hm⟩ := crossed hε
  have hm' : radius m ≤ ε.toNNReal := by rw [←s_radius];exact Real.toNNReal_mono hm
  exact ⟨externalCoveringNumber_pos_iff.mpr h.ne,
    ne_top_of_le_ne_top (h.finite m) (externalCoveringNumber_anti hm')⟩

theorem witness :
    ∃ t : ℝ, HasSum (fun j => s (exponent j)) t ∧ 0 ≤ t ∧ t ≤ 1 ∧
      (∀ i, Function.Bijective (F t i)) ∧
      (∀ i x y, sq (F t i x) (F t i y) ≤ sq x y / 2) ∧
      (∀ i, Function.Bijective (G t i)) ∧
      (∀ i x y, cubeSq (G t i x) (G t i y) ≤ cubeSq x y / 2) ∧
      ∃ (K : Set Plane) (L : Set Space),
        sole (F t) K ∧ sole (G t) L ∧ Prod.fst '' L = K ∧
        Pairwise (fun i j => Disjoint (G t i '' L) (G t j '' L)) ∧
        finiteCounts K ∧ finiteCounts L ∧
        1 ≤ lower K ∧ lower K ≤ smallRate ∧ smallRate < 6/5 ∧ 4/3 ≤ upperBox K ∧
        lower L ≤ smallRate + 3/80 ∧ lower L < 5/4 ∧ 4/3 ≤ upperBox L ∧
        (¬∃ d : ℝ, Tendsto (profile K) (𝓝[>] 0) (𝓝 d)) ∧
        (¬∃ d : ℝ, Tendsto (profile L) (𝓝[>] 0) (𝓝 d)) := by
  obtain ⟨L,hL,hb,h0⟩ := fixed_lift theta_bounds
  let K := Prod.fst '' L
  have hK : Fixed (F θ) K := fixed_plane hL
  have h0' : (0,0) ∈ K := Set.mem_image_of_mem Prod.fst h0
  have hbk := plane_box hb
  have hu : Regular K := ⟨hK.nonempty,plane_six hK hbk⟩
  have hv : Regular L := ⟨hL.nonempty,space_six hL hb⟩
  have kl : lower K ≤ smallRate := small (plane_price hK hbk)
  have ll : lower L ≤ smallRate+3/80 := small (space_price hL hb)
  have kh : 4/3 ≤ upperBox K := hu.large (fun j => lower_plane (approximants j) hK h0')
  have lh : 4/3 ≤ upperBox L := hv.large (fun j => lower_space (approximants j) hL h0)
  exact ⟨θ,theta_sum,theta_bounds.1,theta_bounds.2,F_bij _,sqF _,G_bij _,sqG _,
    K,L,hK.sole (F_contract _),hL.sole (G_contract _),rfl,disjoint_G hb,
    hu.finiteCounts,hv.finiteCounts,segment_lower hK hbk h0',kl,rate_lt,kh,ll,
    by linarith [rate_lt],lh,profile_nonconvergent _ (by linarith [rate_lt]),
    profile_nonconvergent _ (by linarith [rate_lt])⟩

end OscillatingBox
