import SimilarityDimension.JS
import DiagonalDimension.EntropyJoin

/-! The binary two-sample test: refinement, definite gain and the cost of coarse mismatches. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real
variable {Ω Γ X Y : Type*} [Fintype Ω] [Fintype Γ]

def mark (P : Prop) : ℝ := if P then 1 else 0

@[simp] lemma mark_true {P : Prop} (hp : P) : mark P = 1 := if_pos hp
@[simp] lemma mark_false {P : Prop} (hp : ¬P) : mark P = 0 := if_neg hp

lemma mark_nn (P : Prop) : 0 ≤ mark P := by unfold mark; split <;> simp
lemma mark_le (P : Prop) : mark P ≤ 1 := by unfold mark; split <;> simp

lemma mark_mono {P Q : Prop} (h : P → Q) : mark P ≤ mark Q := by
  by_cases hp : P
  · rw [mark_true hp,mark_true (h hp)]
  rw [mark_false hp]
  exact mark_nn _

variable (μ : Law Ω) (f : Bool → Ω → X)

theorem js_cap : JS μ f ≤ mean μ (fun x => mark (f false x ≠ f true x)) := by
  let ρ := indep fair μ
  let z := readBit f
  have hh : CE ρ Prod.snd Prod.fst = ρ.H Prod.fst := by
    rw [CE_snd]
    change mean μ (fun _ => fair.H id) = _
    rw [mean_const]
    exact ((maps_fst fair μ).entropy id).symm
  have hi := CE_exchange ρ Prod.snd Prod.fst z
  rw [hh] at hi
  have ha := CE_coarse ρ (finer Prod.snd z) z Prod.fst (fun _ _ h => (Prod.mk.inj h).2)
  have hl : JS μ f ≤ CE ρ Prod.snd z := by
    change ρ.H Prod.fst - CE ρ z Prod.fst ≤ _
    linarith [CE_nn ρ (finer Prod.snd Prod.fst) z]
  refine hl.trans ?_
  rw [CE_snd]
  refine mean_mono μ fun y => ?_
  by_cases hs : f false y = f true y
  · have heq : (fun b => z (b,y)) = fun _ : Bool => f true y := by
      funext b
      cases b <;> simp [z,readBit,hs]
    rw [heq,H_const]
    exact mark_nn _
  rw [mark_true hs]
  exact (fair.H_mono _ id (fun x x' e => congrArg (fun b => z (b,y)) e)).trans
    (fair_H.le.trans (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))

lemma js_mono (g : Bool → Ω → Y)
    (h : ∀ b x c y, f b x = f c y → g b x = g c y) : JS μ g ≤ JS μ f :=
  sub_le_sub le_rfl (CE_coarse _ (readBit f) (readBit g) Prod.fst
    (fun _ _ e => h _ _ _ _ e))

def testFee (δ : ℝ) := (min (δ/8) (1/2))^2

lemma testFee_pos {δ : ℝ} (hd : 0 < δ) : 0 < testFee δ := by
  unfold testFee
  positivity

theorem js_gain {P : Ω → Ω → Prop} {δ : ℝ} (hd : 0 < δ) (ho : ¬ Offer μ P δ)
    (h : ∀ x y, f false x = f true y → P x y) : testFee δ ≤ JS μ f := by
  set a : ℝ := min (δ/8) (1/2)
  have ha : 0 < a := by unfold a; positivity
  by_contra! he
  change JS μ f < a^2 at he
  apply ho
  apply js_flat μ f ha (min_le_right _ _) _ h
  nlinarith [show a ≤ δ/8 from min_le_left _ _]

end SimilarityDimension
