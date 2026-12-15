import SimilarityDimension.OffsetPair

/-! For an actual report collision the change of suffix is the predicted translation to one fine cell. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Real Metric Topology Filter
variable {a b s t h R C α β : ℝ} {X Y : W A m → E}

open Module
variable [FiniteDimensional ℝ E]

variable {H : Subgroup (Spin E)} {δ c L : ℝ} {k : ℕ}

variable {D} {z : E} {η M : ℝ}

variable {g j l f : ℕ} {τ : ℝ} {x y u v : W A n} {V : Submodule ℝ E}

omit [FiniteDimensional ℝ E] in
lemma light_curve (D : SIFS A E) (j : ℕ) (x y : W A n) (w : W A f) (r : W A k)
    (p q : W A m) :
    D.O y (D.O (cat (w,r)) (D.closeUp (offset j (D.L (cat (w,r)))) p +
      (D.O r)⁻¹ (D.impulse j x y w) - D.closeUp (offset j (D.L (cat (w,r)))) q)) =
    (D.retina j y (cat (w,r)) p-D.retina j y (cat (w,r)) q) +
      (4:ℝ)^j • evalAt (D.B w) (D.par x-D.par y) := by
  rw [add_sub_right_comm,map_add,map_add,impulse_image,retina_tail]

lemma report_clash (ht : n*D.high+octave j+2*grain l ≤ t)
    (hw : 2*grain l ≤ f*D.low) (he : Even l)
    (hxy : D.NextTo j x y) (hu : D.NextTo (j+l/2) x u) (hv : D.NextTo (j+l/2) y v)
    {w : W A f} {r : W A k} {p q : W A m}
    (hc : D.lens t (u,cat (w,r),p) = D.lens t (v,cat (w,r),q)) :
    ‖D.closeUp (offset j (D.L (cat (w,r)))) q -
      (D.closeUp (offset j (D.L (cat (w,r)))) p + (D.O r)⁻¹ (D.impulse j x y w))‖ ≤
        D.blur * exp (-grain l)^2 := by
  rw [norm_sub_rev,←(D.O (cat (w,r))).norm_map,←(D.O y).norm_map,D.light_curve]
  let G := cat (w,r)
  let U := D.retina j x G p
  let V := D.retina j y G p
  let W := D.retina j y G q
  let Z := (4:ℝ)^j • evalAt (D.B w) (D.par x-D.par y)
  have hB : ‖D.B (cat (G,p))-D.B w‖ ≤ exp (-grain l)^2*D.radius := by
    refine (D.B_first w r p).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    rw [sq,←exp_add,show -grain l+ -grain l = -(2*grain l) by ring]
    exact D.L_short hw w
  have h' : ‖U-V-Z‖ ≤ factor E*(exp (-grain l)^2*D.radius) := by
    unfold U V Z
    rw [retina_prefix]
    exact hxy.replace hB
  change ‖V-W+Z‖ ≤ _
  rw [show V-W+Z=(U-W)-(U-V-Z) by abel]
  refine (norm_sub_le _ _).trans ?_
  have h₀ : ‖U-W‖ ≤ _ := within_blur ht he hxy hu hv hc
  unfold blur
  linarith only [h',h₀]

end SIFS

end SimilarityDimension
