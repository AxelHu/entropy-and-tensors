import SimilarityDimension.Residual
import SimilarityDimension.SpanGuard

/-! Entropy equality for a strict full system under the two precise geometric hypotheses. -/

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

def Quiet := ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ D.colorH V n ≤ ε*n

theorem strict_equality (hs : D.Strict) (hf : D.Full) (hv : D.Stable V)
    (hr : D.Recognizes V) (hq : D.Quiet V) : D.s = D.rate := by
  refine D.s_exact.antisymm ?_
  by_contra! hh
  obtain ⟨a,ha,he⟩ := hq ((D.rate-D.s)/2) (by linarith)
  obtain ⟨b,δ,hδ,hb⟩ := D.probe_of_full hf
  have h := D.residual V hs hδ hb hv hr ha
  linarith only [he,h,mul_lt_mul_of_pos_right hh (Nat.cast_pos.mpr ha : (0:ℝ) < a)]

omit [FiniteDimensional ℝ E] in
lemma stable_bot : D.Stable ⊥ := by
  intro n x
  ext y
  rw [turn_mem,Submodule.mem_bot,Submodule.mem_bot,map_eq_zero_iff _ (D.O x).injective]

lemma recognizes_bot : D.Recognizes ⊥ := by
  refine ⟨1,zero_lt_one,1,fun K e he => ⟨0,fun n _ => ?_⟩⟩
  refine ⟨0,0,by simp; positivity,by simp; positivity,fun T => ?_⟩
  obtain ⟨m,hm⟩ := exists_nat_ge (n*D.high/D.low)
  refine ⟨m,n*D.high,le_rfl,(div_le_iff₀ D.low_pos).mp hm,fun j _ _ l _ _ _ x C _ _ =>
    ⟨fun _ => True,fun _ _ => ?_,fun y _ h => ?_⟩⟩
  · simp [response]
    norm_num
  · obtain ⟨u,v,_,_,i,hi⟩ := h
    have hz (z : W A n) : D.moving ⊥ z i = 0 := by
      change coord ((⊥ : Submodule ℝ E).starProjection _) i.2 = _
      simp [coord]
    simp only [amp,hz,mul_zero,sub_self,abs_zero] at hi
    exact ((Real.exp_pos _).not_gt hi).elim

lemma side_bound (n : ℕ) :
    D.colorH V n ≤ (Fintype.card A:ℝ) * Real.log (n+1) + (D.law n).H (D.sideRot V) := by
  let l (x : W A n) := ((D.law n).p x,D.L x)
  refine (H_pair_le (D.law n) l _).trans (add_le_add ?_ le_rfl)
  refine ((D.law n).H_code l counts ?_).trans_eq (by simp [Real.log_pow])
  intro x y he
  refine Prod.ext ?_ (D.L_read x y he)
  change ∏ i, D.μ.p (x i) = ∏ i, D.μ.p (y i)
  rw [prod_counts x D.μ.p,prod_counts y D.μ.p,he]

theorem quiet_of_side (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (D.law n).H (D.sideRot V) ≤ ε*n) : D.Quiet V := by
  intro ε he
  have hp : 0 < ε/2 := by positivity
  obtain ⟨n,hn,hl,hu⟩ := (eventually_and.mpr ⟨eventually_gt_atTop (0:ℕ),
    eventually_and.mpr ⟨log_small (Fintype.card A) hp,h _ hp⟩⟩).exists
  exact ⟨n,hn,by linarith [D.side_bound V n]⟩

theorem strict_slow (hs : D.Strict) (hf : D.Full)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (D.law n).H D.O ≤ ε*n) :
    D.s = D.rate := by
  refine D.strict_equality ⊥ hs hf D.stable_bot D.recognizes_bot (D.quiet_of_side ⊥ ?_)
  intro e he
  filter_upwards [h _ he] with n hn
  exact ((D.law n).H_mono _ D.O fun x y e => funext fun z => by rw [sideRot,sideRot,e]).trans hn


end SIFS

end SimilarityDimension
