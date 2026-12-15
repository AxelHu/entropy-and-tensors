import DiagonalDimension.Exposed
import DiagonalDimension.PacketBounds
import DiagonalDimension.Concave

/-! The actual history pays for all successful perturbations, with a fixed prefix cost. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I J : Type*} [Fintype A] [Fintype I] [Fintype J] [DecidableEq J] {t : ℕ}

namespace DIFS
variable (D : DIFS A I) (S : Finset I) (ε : ℝ) (B : Bundle t J)

lemma rest_mixture (n : ℕ) :
    mean (D.law t) (fun x => D.exposed S (D.noiseLaw S ε B x) (D.noise S ε B x)
      n (D.L x) (D.P S x)) ≤ D.rest S t n := by
  let ν x := indep (D.law n) (D.noiseLaw S ε B x)
  let k x (p : W A n × (J → W A t)) := D.tailKey (D.L x) (D.P S x + D.noise S ε B x p.2) p.1
  let f x (p : W A n × (J → W A t)) := D.fine S (D.P S x + D.noise S ε B x p.2) p.1
  refine conditional_mixture (D.law t) ν k f (indep (D.law t) (D.law n)) (fun z => D.tailKey (D.L z.1) (D.P S z.1) z.2)
    (fun z => D.fine S (D.P S z.1) z.2) ?_
  intro u
  let g s p := mean (D.law n) (fun y => u (D.tailKey s p y) (D.fine S p y))
  refine Eq.trans ?_ ((D.packet_mixture S ε B g).trans
    (mean_indep (D.law t) (D.law n) (fun x y =>
      u (D.tailKey (D.L x) (D.P S x) y) (D.fine S (D.P S x) y))).symm)
  refine mean_eq _ fun x _ => ?_
  exact (mean_indep (D.law n) (D.noiseLaw S ε B x)
    (fun y z => u (k x (y,z)) (f x (y,z)))).trans (mean_mul _ _ _)

def averaged (n : ℕ) :=
  mean (D.law t) (fun x => D.N S (D.noiseLaw S ε B x) (D.noise S ε B x) n)

theorem packet_fee (hε : 0 < ε) (n : ℕ) :
    D.F S t + D.averaged S ε B n ≤
      D.F S (t+n) + D.cost + (Fintype.card I:ℝ) * penalty 2 := by
  have h := mean_mono (D.law t) fun x =>
    D.exposed_lower S (D.noiseLaw S ε B x) (D.noise S ε B x) n (D.L x) (D.P S x)
      (D.noise_upper S ε B hε x)
  rw [mean_add,mean_add,mean_const,mean_const] at h
  unfold averaged cost seriesFee
  linarith only [h,D.rest_mixture S ε B n,D.pay_prefix S t n]

end DIFS

end DiagonalDimension
