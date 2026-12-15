import SimilarityDimension.Launch
import SimilarityDimension.Windows

/-! A scalar- and weight-preserving pairing of short words with uniformly visible movement on at least one guard. -/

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

variable {c C δ ε s : ℝ} {B : List A → Prop}

def Encounter (b : ℕ) (s c C : ℝ) (v v' : W A n) :=
  (D.law n).p v = (D.law n).p v' ∧ D.L v = D.L v' ∧
    (∀ z, ‖z‖ ≤ D.radius → exp s * ‖D.O v z-D.O v' z‖ ≤ C) ∧
    (∀ z, ‖z‖ ≤ D.radius → ∃ u : W A b,
      c ≤ exp s * D.impact v v' (D.F u z) ∧ exp s * D.impact v v' (D.F u z) ≤ C)

lemma encounter_sym (v v' : W A n) (h : D.Encounter b s c C v v') :
    D.Encounter b s c C v' v := by
  obtain ⟨hp,hl,ho,he⟩ := h
  refine ⟨hp.symm,hl.symm,fun z hz => ?_,fun z hz => ?_⟩
  · rw [norm_sub_rev]; exact ho z hz
  simp_rw [D.impact_sym v' v]
  exact he z hz

lemma encounter_irr (hc : 0 < c) (v : W A n) : ¬D.Encounter b s c C v v := by
  intro h
  obtain ⟨u,ha,_⟩ := h.2.2.2 0 (by simp)
  simp [impact] at ha
  exact hc.not_ge ha

def sensor (n b : ℕ) (s c C : ℝ) (hc : 0 < c) :=
  (maximal_matching (D.Encounter (n:=n) b s c C) (D.encounter_sym · ·)
    (D.encounter_irr hc)).choose

lemma sensor_spec (n b : ℕ) (s c C : ℝ) (hc : 0 < c) :
    Compatible (D.Encounter b s c C) (D.sensor n b s c C hc) ∧
    ∀ x y, D.Encounter b s c C x y →
      Moves (D.sensor n b s c C hc) x ∨ Moves (D.sensor n b s c C hc) y :=
  (maximal_matching _ (D.encounter_sym · ·) (D.encounter_irr hc)).choose_spec

def flashes (τ : W A n → W A n) := mean (D.law n) (fun v => mark (Moves τ v))
def flash (b : ℕ) (s c C : ℝ) (τ : W A n → W A n) : Check A n b :=
  fun v u w => Moves τ v ∧ c ≤ exp s * D.impact v (τ v) (D.F u (D.trn w)) ∧
    exp s * D.impact v (τ v) (D.F u (D.trn w)) ≤ C

def floorMass (b : ℕ) := letI := D.letters; univ.inf' univ_nonempty (D.law b).p

lemma floor_pos (b : ℕ) : 0 < D.floorMass b := by
  letI := D.letters
  unfold floorMass
  rw [lt_inf'_iff]
  exact fun w _ => words_pos D.μ D.pos w

lemma floor_le (w : W A b) : D.floorMass b ≤ (D.law b).p w := by
  letI := D.letters
  exact inf'_le _ (mem_univ w)

lemma flashes_guard {τ : W A n → W A n} (h : Compatible (D.Encounter b s c C) τ)
    (w : List A) : D.floorMass b * D.flashes τ ≤
    mean (D.law n) (fun v => mean (D.law b) (fun u => mark (D.flash b s c C τ v u w))) := by
  rw [flashes,←mean_left]
  refine mean_mono _ fun v => ?_
  by_cases hv : Moves τ v
  · rw [mark_true hv,mul_one]
    have hh : ‖D.trn w‖ ≤ D.radius := by
      have hx := D.Bcap w.get
      simpa [SIFS.B] using hx
    obtain ⟨u,hu⟩ := (h.2 v hv).2.2.2 _ hh
    refine (D.floor_le u).trans ?_
    refine le_trans ?_ (single_le_sum (f:=fun a => (D.law b).p a *
      mark (D.flash b s c C τ v a w)) (fun _ _ => mul_nonneg ((D.law b).nn _)
        (mark_nn _)) (mem_univ u))
    dsimp only
    rw [mark_true (show D.flash b s c C τ v u w from ⟨hv,hu⟩),mul_one]
  rw [mark_false hv,mul_zero]
  exact mean_nn _ fun _ => mark_nn _

end SIFS

end SimilarityDimension
