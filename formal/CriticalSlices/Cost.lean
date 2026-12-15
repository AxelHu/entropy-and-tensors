import CriticalSlices.Board

/-! A geometric tail estimate uniform in the common contraction ratio. -/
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
open MeasureTheory Metric
variable (D : SIFS A E) (V R : Space E) (f : ∀ n : ℕ, W A n → Prop)
    {n : ℕ} {b a K : ℝ}

lemma cost_cell (h : Quota D V R f b n) (hb : b < a)
    (c : Code A E (gap D) n) :
    (∑ w : ↥(sample D V R f c), (D.L w.val)^a) ≤ Real.exp (-((a-b)*D.low)*n) := by
  let t := sample D V R f c
  by_cases ht : t.Nonempty
  · obtain ⟨x,hx⟩ := ht
    have ht' : 0 < (t.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨x,hx⟩)
    obtain ⟨hc,hi,_⟩ := sampled D V R f c
    have hs (y) (hy : y ∈ t) := (hc y hy).1.trans (hc x hx).1.symm
    have he : (∑ w : ↥t, D.L w.val ^ a) = (t.card:ℝ) * D.L x ^ a := by
      have he (w : ↥t) : D.L w.val = D.L x := fixed D V _ (hs _ w.2)
      simp only [he,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    rw [he,Real.rpow_def_of_pos (D.Lpos x),←Real.exp_log ht',←Real.exp_add,Real.exp_le_exp]
    have h' : Real.log t.card ≤ b * (-Real.log (D.L x)) :=
      (Real.log_le_iff_le_exp ht').mpr (h x t (fun y hy => ⟨hs y hy,(hc y hy).2⟩) hi)
    have ha : (n:ℝ)*D.low ≤ -Real.log (D.L x) := D.low_le x
    linarith only [h',mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hb.le)]
  · have hi : IsEmpty ↥t := ⟨fun x => ht ⟨x.val,x.2⟩⟩
    change (∑ w : ↥t, D.L w.val ^ a) ≤ _
    rw [Fintype.sum_empty]
    exact (Real.exp_pos _).le

lemma cost (h : Quota D V R f b n) (ha : 0 ≤ a) (hb : b < a) (hK : 0 ≤ K)
    (hc : Real.log (Fintype.card (Code A E (gap D) n)) ≤ ((a-b)*D.low/2)*n) :
    (∑ i : Tokens D V R f n, ediam (ballAt D V R f K i) ^ a) ≤
      (ENNReal.ofReal (Real.exp (-((a-b)*D.low/2))))^n * ENNReal.ofReal ((2*K)^a) := by
  have hq : 0 ≤ (2*K)^a := Real.rpow_nonneg (by positivity) _
  suffices hs : (∑ i : Tokens D V R f n, D.L i.2.val ^ a) ≤ Real.exp (-((a-b)*D.low/2)*n) by
    calc
      _ ≤ ∑ i : Tokens D V R f n, ENNReal.ofReal ((D.L i.2.val)^a * (2*K)^a) := by
        refine sum_le_sum fun i _ => ?_
        have hm := ENNReal.rpow_le_rpow (width D V R f K i) ha
        rwa [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (D.Lpos _).le (by positivity)) ha,
          Real.mul_rpow (D.Lpos _).le (by positivity)] at hm
      _ ≤ _ := by
        rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ =>
          mul_nonneg (Real.rpow_nonneg (D.Lpos _).le _) hq),←sum_mul,
          ←ENNReal.ofReal_pow (Real.exp_pos _).le,←Real.exp_nat_mul,
          ←ENNReal.ofReal_mul (Real.exp_pos _).le,mul_comm (n:ℝ)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hs hq)
  rw [Fintype.sum_sigma]
  refine (sum_le_sum (fun c _ => cost_cell D V R f h hb c)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,←Real.exp_log (by positivity :
    0 < (Fintype.card (Code A E (gap D) n):ℝ)),←Real.exp_add,Real.exp_le_exp]
  linarith only [hc]

end Stripe
end FixedSlices
