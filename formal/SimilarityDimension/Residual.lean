import SimilarityDimension.Estimate

/-! If the packet tests exist, the exact entropy gap is bounded by the entropy of the side action alone. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

open Filter Topology
variable (V : Submodule ℝ E) {b a : ℕ} {δ ε : ℝ}

theorem allowance (hs : D.Strict) (hd : 0 < δ) (h : D.Spans b δ)
    (hr : D.Recognizes V) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, 0 < k →
      ∀ᶠ n : ℕ in atTop, ∀ {c : ℝ} {f : ℕ}, ∀ L : D.Record V n k c f,
        L.Cheap ε → D.exactH n ≤ c+n*D.s + n*ε*Z := by
  obtain ⟨τ,hτ,M,hr⟩ := hr
  obtain ⟨C⟩ := calibrate hτ M
  obtain ⟨a,ha,hu⟩ := choose_width hτ (breadth E)
  obtain ⟨r,q,d,hg,ht⟩ := D.effective_scales (row V)
  refine ⟨_,meter_pos C ha (breadth E),fun ε he k hk => ?_⟩
  obtain ⟨η,hη,hi⟩ := D.initial_small (D.toll+q*(2*(breadth E:ℝ))) he
  obtain ⟨N,hN⟩ := hr (C.reach d) η hη
  filter_upwards [eventually_ge_atTop N,D.frugal hs hd h k he,hi] with n hn hw h0
  obtain ⟨s,g,h1,h2,h3⟩ := hN n hn
  obtain ⟨w,hw,hf⟩ := hw
  intro c f L hc
  let P := (atlas L hw).route s k
  have hb (T : ℕ) : (P.stages T).card ≤ q*(n+3)^d :=
    card_image_le.trans (ht n s _ (P.occupies (hg n) T))
  exact estimate L hw P C ha hu hk he hc hf (h0 s g h1 h2).1 (h0 s g h1 h2).2 hb h3

theorem cheap_books (hv : D.Stable V) (ha : 0 < a) (he : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∀ t : ℕ, ∃ L : D.Record V (t*a) k (t*D.colorH V a)
        (((k+1)^Fintype.card (W A a))^t), L.Cheap ε := by
  obtain ⟨k,hk,hp⟩ := ((log_small (Fintype.card (W A a)) (mul_pos (Nat.cast_pos.mpr ha) he)).and
    (eventually_gt_atTop (0:ℕ))).exists
  refine ⟨k,hp,fun t => ?_⟩
  obtain ⟨L⟩ := D.records V hv t a k
  refine ⟨L,fun v => (L.sum_price v).trans ?_⟩
  rw [Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left hk.le (Nat.cast_nonneg (α:=ℝ) t)]

theorem residual (hs : D.Strict) (hd : 0 < δ) (h : D.Spans b δ)
    (hv : D.Stable V) (hr : D.Recognizes V) (ha : 0 < a) :
    (D.rate - D.s) * a ≤ D.colorH V a := by
  obtain ⟨Z,hZ,hl⟩ := D.allowance V hs hd h hr
  by_contra! hh
  let ε := ((D.rate - D.s)*a-D.colorH V a)/(2*a*Z)
  have he : 0 < ε := div_pos (sub_pos.mpr hh) (by positivity)
  have hm : ε*(2*a*Z) = (D.rate-D.s)*a-D.colorH V a := div_mul_cancel₀ _ (by positivity)
  obtain ⟨k,hk,hk'⟩ := D.cheap_books V hv ha he
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hl ε he k hk)
  let t := N+1
  have ht : N ≤ t*a := Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ ha)
  obtain ⟨L,hL⟩ := hk' t
  have hu := hN (t*a) ht L hL
  have ht' : 0 < t := Nat.succ_pos _
  have hn := Nat.mul_pos ht' ha
  have hx : D.rate * (↑(t*a):ℝ) ≤ D.exactH (t*a) :=
    (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp (D.exact_sub.lim_le_div D.exact_bdd hn.ne')
  rw [Nat.cast_mul] at hu hx
  linarith only [hu,hx,congrArg (fun z : ℝ => (t:ℝ)*z) hm,
    mul_lt_mul_of_pos_left hh (Nat.cast_pos.mpr ht' : (0:ℝ) < t)]


end SIFS

end SimilarityDimension
