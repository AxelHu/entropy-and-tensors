import SimilarityDimension.Stage
import SimilarityDimension.JumpEnds

/-! Lift a word coupling through the stopping rule while retaining a uniform fraction of its jump probability. -/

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

variable {N M : ℕ}

variable {Γ : Type*} [Fintype Γ] {σ : Law Γ} {r : Γ → Bool → W A M}
variable {c C δ η : ℝ}

def withEnds (N : ℕ) (σ : Law Γ) := indep (D.law N) (indep σ (D.law 1))

def onDraw (r : Γ → Bool → W A M) (w : W A N × Γ × W A 1) (b : Bool) : Draw A N M :=
  (w.1,r w.2.1 b,w.2.2)

lemma draw_law (N : ℕ) (hr : ∀ b, maps σ (D.law M) (fun x => r x b)) (b : Bool) :
    maps (D.withEnds N σ) (D.cards N M) (fun w => onDraw r w b) :=
  maps_pair _ _ (maps_id _) (maps_pair _ _ (hr b) (maps_id _))

lemma draw_mid (N : ℕ) (σ : Law Γ) :
    maps (D.withEnds N σ) σ (fun w => w.2.1) := (maps_snd _ _).action (maps_fst _ _)

lemma draw_fee (K : ℝ) (hr : ∀ x, 0 < σ.p x → D.L (r x false) = D.L (r x true))
    (i : Fin (N+1)) (w : W A N × Γ × W A 1) (hw : 0 < (D.withEnds N σ).p w) (b : Bool) :
    D.slip K i (onDraw r w false) = D.slip K i (onDraw r w b) := by
  cases b
  · rfl
  simp only [slip,stem,L_cat,onDraw,ell,hr w.2.1 ((D.draw_mid N σ).positive hw)]

def jumpMass (σ : Law Γ) (r : Γ → Bool → W A M) (t c C δ : ℝ) :=
  mean σ (fun w => mark ((D.pose (r w false)).Jump (D.pose (r w true)) D.radius t c C δ))

variable (h₁ : M*D.high ≤ K) (h₂ : K+2*D.high ≤ N*D.low)
  (hr : ∀ b, maps σ (D.law M) (fun x => r x b))

def attached := (D.stopping h₁ h₂).pull (D.draw_law N hr false)

lemma attached_floor : ∀ x, D.rebate ≤ ∑ i, (D.attached h₁ h₂ hr).v i x :=
  fun x => D.slip_floor h₁ (le_trans (by linarith [D.high_pos]) h₂) _

def attachPair (r : Γ → Bool → W A M) (w : Fin (N+1) × W A N × Γ × W A 1)
    (b : Bool) : Slips A N M := (w.1,onDraw r w.2 b)

lemma attached_law (hh : ∀ x, 0 < σ.p x → D.L (r x false) = D.L (r x true)) (b : Bool) :
    maps (D.attached h₁ h₂ hr).law (D.stopping h₁ h₂).law (fun w => attachPair r w b) :=
  (D.stopping h₁ h₂).lift _ (D.draw_law N hr b) (fun i w hw => D.draw_fee K hh i w hw b)

lemma attached_capture (hd : δ ≤ c/2) (he : δ ≤ η) :
    D.rebate * D.jumpMass σ r t c C δ ≤
    mean (D.attached h₁ h₂ hr).law (fun w =>
      mark ((D.stage (attachPair r w false)).Jump (D.stage (attachPair r w true))
        D.radius t (c/2) (exp D.high*(C+c/2)) η)) := by
  rw [jumpMass,←D.draw_mid N σ]
  refine ((D.attached h₁ h₂ hr).lower (D.attached_floor h₁ h₂ hr) _
    (fun _ => mark_nn _)).trans ?_
  refine mean_mono _ fun w => mark_mono fun e => ?_
  exact D.jump_end w.2.2.2 hd he (D.jump_past
    (SimilarityDimension.front D.dummy w.1.val w.2.1) e)

end SIFS

end SimilarityDimension
