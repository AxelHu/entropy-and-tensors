import SimilarityDimension.ShortArc

/-! Uniform arc construction for every active displacement above a fixed exponential threshold. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module Filter Topology Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {K : Subgroup (Spin E)} {X Y : Op E} {t : ℝ}

variable {H : Subgroup (Spin E)} {r : ℝ}

open Real
variable {s d R Q τ : ℝ} {z : E} {m : ℕ}


lemma late_exp (hτ : 0 < τ) (C : ℝ) : ∀ᶠ u : ℝ in atTop, C < exp (τ*u) := by
  filter_upwards [eventually_ge_atTop (C/τ)] with u hu
  have hh := (div_le_iff₀ hτ).mp hu
  linarith only [hh,add_one_le_exp (τ*u)]

lemma late_charge {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ u : ℝ in atTop, C*exp (a*u) ≤ exp (b*u) := by
  filter_upwards [late_exp (sub_pos.mpr hab) C] with u hu
  rw [show b*u=(b-a)*u+a*u by ring,exp_add]
  exact mul_le_mul_of_nonneg_right hu.le (exp_pos _).le

lemma late_discount (hτ : 0 < τ) (C : ℝ) :
    ∀ᶠ u : ℝ in atTop, exp (C-τ*u) ≤ exp (-(τ/2*u)) := by
  filter_upwards [eventually_ge_atTop (2*C/τ)] with u hu
  exact exp_le_exp.mpr (by linarith only [(div_le_iff₀ hτ).mp hu])

theorem active_arc (hc : IsClosed (H : Set (Spin E))) (hτ : 0 < τ) (R Q : ℝ) :
    ∀ᶠ u : ℝ in atTop, ∀ z : E, ‖z‖ ≤ R → exp (-(τ*u)) ≤ ‖(active H).starProjection z‖ →
      ∃ m : ℕ, exp ((1-2*τ)*u) ≤ m ∧ Nonempty (ShortArc H z R Q (exp (-u)) m) := by
  obtain ⟨c,hc',hv⟩ := velocity hc
  filter_upwards [late_exp hτ (Q/c)] with u hu
  intro z hz ht
  obtain ⟨X,hx,hb,hh⟩ := hv z
  let d := exp ((-2+2*τ)*u)
  have hd : 0 < d := exp_pos _
  have hv' := (mul_le_mul_of_nonneg_left ht hc'.le).trans hh
  have h0 := norm_pos_iff.mp ((mul_pos hc' (exp_pos _)).trans_le hv')
  refine ⟨⌈exp ((1-2*τ)*u)⌉₊,Nat.le_ceil _,hx.arc hc hb hz h0 hd.le ?_ (fun i => ?_)⟩
  · refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hv' hd.le)
    have hk := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc').mp hu) (sq_pos_of_pos (exp_pos (-u)))
    refine hk.trans_eq ?_
    unfold d
    rw [mul_comm (exp (τ*u)),mul_assoc c,mul_left_comm _ c,sq,←exp_add,←exp_add,←exp_add]
    congr 2; ring
  have hi : (i.val:ℝ) < exp ((1-2*τ)*u) := Nat.lt_ceil.mp i.isLt
  refine (mul_le_mul_of_nonneg_right hi.le hd.le).trans_eq ?_
  unfold d;rw [←exp_add];congr 1; ring

end SimilarityDimension
