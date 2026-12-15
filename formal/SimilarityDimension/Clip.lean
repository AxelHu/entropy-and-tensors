import SimilarityDimension.Scenes

/-! The finite stopped-prefix decomposition, at either of the two scales used in the detector. -/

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


abbrev Lead (A : Type*) (m : ℕ) := Slips A (m-1) 0

def joins (v : Lead A m) (w : W A m) := D.filled (v,w)

lemma clip {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (he : a+d+4*D.high ≤ m*D.low) :
    ∃ q : Law (Lead A m),
      maps (indep q (D.law m)) (D.law m) (fun w => D.joins w.1 w.2) ∧
      ∀ i, 0 < q.p i →
        D.Scene (D.closeUp a ∘ D.joins i) D.alpha 1 (2*D.radius*exp (-d)) := by
  have hp := D.high_pos
  have hm : 1 ≤ m := by
    by_contra! ht
    rw [show m=0 by omega,Nat.cast_zero] at he
    linarith
  have h1 : (0:ℕ)*D.high ≤ a := by simpa
  have h2 : a+2*D.high ≤ ((m-1:ℕ):ℝ)*D.low := by
    rw [Nat.cast_sub hm,Nat.cast_one]
    linarith [D.low_high]
  refine ⟨(D.stopping h1 h2).law,D.maps_filled h1 h2 (by omega),fun i hi => ?_⟩
  let w := D.stamp i.1 i.2
  have ht := D.stage_range h1 h2 i hi
  let Y (x : W A m) := D.closeUp a (D.joins i x)
  let Z (x : W A m) := exp a • D.F w (D.B x)
  have h3 (x : W A m) : ‖Y x-Z x‖ ≤ exp (-d)*D.radius := by
    have hj : i.1.val+0+1 ≤ m := by have := i.1.isLt;omega
    have hh := D.pad_error hj w x (by linarith : a+d ≤ m*D.low)
    change ‖exp a • D.B (pad w x)-exp a • D.F w (D.B x)‖ ≤ _
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg (exp_pos _).le,norm_sub_rev]
    refine (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans_eq ?_
    rw [←mul_assoc,←exp_add,show a+ -(a+d) = -d by ring]
  refine ⟨D.O w,exp a * D.L w,ht.1,ht.2,fun x y => ?_⟩
  have hz : (exp a * D.L w) • D.O w (D.B x-D.B y) = Z x-Z y := by
    simp [Z,F,←smul_sub,←map_sub,mul_smul]
  change ‖Y x-Y y - _‖ ≤ _
  rw [hz,show Y x-Y y-(Z x-Z y)=(Y x-Z x)-(Y y-Z y) by abel]
  exact (norm_sub_le _ _).trans (by linarith only [h3 x,h3 y])

def Ready (m : ℕ) (a h : ℝ) := 0 ≤ a ∧ 0 ≤ h ∧ a+2*h+4*D.high ≤ m*D.low

variable {D}

lemma Ready.first (h₀ : D.Ready m a h) :
    ∃ q : Law (Lead A m),
      maps (indep q (D.law m)) (D.law m) (fun w => D.joins w.1 w.2) ∧
      ∀ i, 0 < q.p i →
        D.Scene (D.closeUp a ∘ D.joins i) D.alpha 1 (2*D.radius*exp (-h)^2) := by
  rw [sq,←exp_add,show -h+ -h= -(2*h) by ring]
  exact D.clip h₀.1 (by linarith [h₀.2.1]) h₀.2.2

lemma Ready.second (h₀ : D.Ready m a h) :
    ∃ q : Law (Lead A m),
      maps (indep q (D.law m)) (D.law m) (fun w => D.joins w.1 w.2) ∧
      ∀ i, 0 < q.p i →
        D.Scene (D.B ∘ D.joins i) (exp (-h)*D.alpha) (exp (-h)) (2*D.radius*exp (-h)^2) := by
  obtain ⟨q,hq,hp⟩ := D.clip h₀.2.1 h₀.2.1 (by linarith [h₀.1,h₀.2.2] : h+h+4*D.high ≤ m*D.low)
  refine ⟨q,hq,fun i hi => ?_⟩
  have he := (hp i hi).scale (exp_pos (-h)).le
  rw [mul_one,show exp (-h)*(2*D.radius*exp (-h)) = 2*D.radius*exp (-h)^2 by ring] at he
  simpa only [Function.comp_def,closeUp,smul_smul,←exp_add,neg_add_cancel,exp_zero,one_smul] using he

end SIFS

end SimilarityDimension
