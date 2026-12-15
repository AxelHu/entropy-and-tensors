import SimilarityDimension.LocalPrice

/-! A guarded local exchange: success has a fixed minimum probability and every successful pair meets a common cover. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Real
variable {k : ℕ} {t K : ℝ}

variable {N M b ℓ : ℕ}

variable {B P : List A → Prop} {H : Check A n b} {a : ℝ}

def Contract (M : ℕ) (t a : ℝ) (B : List A → Prop) (H : Check A n b) :=
  ∃ τ : W A n → W A n, maps (D.law n) (D.law n) τ ∧
    ∀ x w : List A, x.length+(n+(b+w.length)) = M → D.Crossing t w →
      a ≤ mean (D.law n) (fun v => mean (D.law b) (fun u => mark (H v u w))) ∧
      ∀ v u, H v u w → H (τ v) u w ∧
        (B (x ++ segment v u w) ∨ B (x ++ segment (τ v) u w))

lemma detected (h : D.LocalAt P t) {w : List A} (hw : D.Crossing t w)
    (H : Check A n b) (x : List A) (v : W A n) (u : W A b) :
    (¬P (x ++ segment v u w) ∧ D.alarm H t (x ++ segment v u w)) ↔
      (¬P w ∧ H v u w) := by
  rw [h _ _ hw ((segment_suffix v u w).trans (List.suffix_append _ _))]
  exact and_congr_right fun _ => D.alarm_exact H v u hw (List.suffix_append _ _)

lemma contract_lo (hs : D.space M n b t) (hh : D.Contract M t a B H) (hp : D.LocalAt P t) :
    a * (1 - D.freq M P) ≤ D.freq M (fun z => ¬P z ∧ D.alarm H t z) := by
  obtain ⟨τ,_,ht⟩ := hh
  rw [←freq_compl,←price_times]
  refine D.local_price hs _ _ fun x w he hc => ?_
  rw [D.local_const _ _ _ _ _ (c:=a*mark (¬P w)) (by
    intro v u
    rw [hp _ _ hc ((segment_suffix v u w).trans (List.suffix_append _ _))])]
  unfold localPrice
  by_cases hw : P w
  · rw [mark_false (not_not.mpr hw),mul_zero]
    exact mean_nn _ fun _ => mean_nn _ fun _ => mark_nn _
  rw [mark_true hw,mul_one]
  exact (ht x w he hc).1.trans (mean_mono _ fun v => mean_mono _ fun u => mark_mono
    (fun hh => (D.detected hp hc H x v u).mpr ⟨hw,hh⟩))

lemma contract_hi (hs : D.space M n b t) (hh : D.Contract M t a B H) (hp : D.LocalAt P t) :
    D.freq M (fun z => ¬P z ∧ D.alarm H t z) ≤
      2 * D.freq M (fun z => B z ∧ (¬P z ∧ D.alarm H t z)) := by
  obtain ⟨τ,hτ,ht⟩ := hh
  rw [←price_times]
  refine D.local_price hs _ _ fun x w he hc => ?_
  let Q (z : List A) := ¬P z ∧ D.alarm H t z
  let f (v : W A n) (u : W A b) := mark (B (x ++ segment v u w) ∧ Q (x ++ segment v u w))
  have hf (v) (u) : 0 ≤ f v u := mark_nn _
  rw [D.local_times]
  unfold localPrice
  rw [two_mul]
  change _ ≤ mean (D.law n) (fun v => mean (D.law b) (f v)) +
    mean (D.law n) (fun v => mean (D.law b) (f v))
  conv_rhs => rhs; rw [←hτ]
  rw [←mean_add]
  refine mean_mono _ fun v => ?_
  rw [←mean_add]
  refine mean_mono _ fun u => ?_
  change mark (Q (x ++ segment v u w)) ≤ f v u + f (τ v) u
  by_cases hz : Q (x ++ segment v u w)
  · rw [mark_true hz]
    obtain ⟨hn,hy⟩ := (D.detected hp hc H x v u).mp hz
    obtain ⟨hi,hv|hv⟩ := (ht _ _ he hc).2 v u hy
    · exact le_add_of_le_of_nonneg (mark_true ⟨hv,hz⟩).ge (hf _ _)
    exact le_add_of_nonneg_of_le (hf _ _)
      (mark_true ⟨hv,(D.detected hp hc H x (τ v) u).mpr ⟨hn,hi⟩⟩).ge
  rw [mark_false hz]
  exact add_nonneg (hf _ _) (hf _ _)

end SIFS

end SimilarityDimension
