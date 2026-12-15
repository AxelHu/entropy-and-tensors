import SimilarityDimension.Pulse

/-! Total shifted-grid surcharge is bounded by the two endpoints' wallets. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real MeasureTheory

variable {Ω K I : Type*} [Fintype Ω] [Fintype I]

open AffineOverlap

variable (μ : Law Ω) (k : Ω → K) (X : Ω → I → ℝ)

lemma paid_pair {P : Pairing μ} {f : Ω → Ω → ℝ → ℝ} {B : Ω → Ω → ℝ}
    (h : ∀ x y, 0 < P.w x y → Paid (f x y) (B x y)) :
    Paid (fun t => P.avg fun x y => f x y t) (P.avg B) := by
  refine Paid.sum univ (f:=fun x t => ∑ y, P.w x y * f x y t)
    (B:=fun x => ∑ y, P.w x y * B x y) fun x _ =>
    Paid.sum univ (f:=fun y t => P.w x y * f x y t) (B:=fun y => P.w x y * B x y)
      fun y _ => ?_
  rcases (P.nn x y).eq_or_lt with he|hp
  · simp [←he,Paid]
  exact (h x y hp).scale hp.le

def invoice (a : ℝ) (x y : Ω) := ∑ l, separationFee X k x y l a

def predicted (x y : Ω) := ∑ l : I × Fin (2*4+1), 8 * √|X x l.1-X y l.1|

omit [Fintype Ω] in
lemma invoice_nn (a : ℝ) (x y : Ω) : 0 ≤ invoice k X a x y :=
  sum_nonneg fun _ _ => mul_nonneg (zero_le_one.trans (premium_ge _)) (mark_nn _)

lemma invoice_paid (h : Fits X k) :
    Paid (fun t => (within μ k).avg (invoice k X t)) ((within μ k).avg (predicted X)) := by
  refine paid_pair μ (f:=fun x y t => invoice k X t x y) fun x y hp => ?_
  exact Paid.sum univ (f:=separationFee X k x y)
    (B:=fun l => 8 * √|X x l.1-X y l.1|) fun l _ =>
    separation_paid X k h x y (within_cell _ _ hp).symm l

def cutPrice (I : Type*) [Fintype I] := 16 * ((Fintype.card (I × Fin (2*4+1)):ℝ)+1)
lemma cutPrice_pos : 0 < cutPrice I := by unfold cutPrice; positivity

def Ticket (w : Ω → ℝ) :=
  ∀ x y, k x = k y → ∀ i, √|X x i-X y i| ≤ w x + w y

lemma prediction_bound {w : Ω → ℝ} (h : Ticket k X w) (hw : ∀ x, 0 ≤ w x) :
    (within μ k).avg (predicted X) ≤ cutPrice I * mean μ w := by
  have ha := (within μ k).mono (f:=predicted X)
    (g:=fun x y => ((Fintype.card (I × Fin (2*4+1)):ℝ)+1) * 8 * (w x+w y))
  refine (ha fun x y hp => ?_).trans_eq ?_
  · refine (sum_le_sum (s:=univ) fun l _ =>
      mul_le_mul_of_nonneg_left (h x y (within_cell _ _ hp).symm l.1)
        (by norm_num : (0:ℝ)≤8)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (hw x) (hw y))
  rw [Pairing.scale,Pairing.add _ (fun x _ => w x) (fun _ y => w y),
    Pairing.first,Pairing.second]
  unfold cutPrice mean
  ring

lemma prediction_cap (h : Fits X k) : (within μ k).avg (predicted X) ≤ cutPrice I := by
  refine (prediction_bound μ k X (w:=fun _ => 1) ?_ (fun _ => zero_le_one)).trans_eq ?_
  · intro x y e i
    exact sqrt_le_iff.mpr ⟨by norm_num,by linarith [h x y e i]⟩
  rw [mean_const,mul_one]

end SimilarityDimension
