import SimilarityDimension.Matching
import SimilarityDimension.LocalPrice

/-! A single set of exceptional words blocks all sufficiently small-angle jumps. -/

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

variable {c C δ ε : ℝ}

def pairEdge (t c C δ : ℝ) (x y : W A M) :=
  (D.law M).p x = (D.law M).p y ∧ (D.pose x).Jump (D.pose y) D.radius t c C δ

lemma edge_sym (x y : W A M) (h : D.pairEdge t c C δ x y) : D.pairEdge t c C δ y x := by
  obtain ⟨hp,hl,hc,hC,ho⟩ := h
  refine ⟨hp.symm,hl.symm,?_,?_,?_⟩
  · rwa [norm_sub_rev]
  · rwa [norm_sub_rev]
  intro z hz
  rw [norm_sub_rev]
  exact ho z hz

lemma edge_irr (hc : 0 < c) (x : W A M) : ¬D.pairEdge t c C δ x x := by
  intro h
  have he := h.2.2.1
  simp at he
  exact hc.not_ge he

def Covers (M : ℕ) (t c C δ : ℝ) (B : List A → Prop) :=
  ∀ x y : W A M, D.pairEdge t c C δ x y → B (List.ofFn x) ∨ B (List.ofFn y)

theorem jump_cover (hc : 0 < c) (h : D.SmallJumps M t c C δ ε) :
    ∃ B, D.Covers M t c C δ B ∧ D.freq M B ≤ ε := by
  obtain ⟨τ,⟨hf,hp⟩,he⟩ := maximal_matching (D.pairEdge (M:=M) t c C δ)
    (D.edge_sym · ·) (D.edge_irr hc)
  let B (z : List A) := ∃ x : W A M, List.ofFn x = z ∧ Moves τ x
  have hb (x : W A M) : B (List.ofFn x) ↔ Moves τ x := by
    exact ⟨by rintro ⟨y,hy,hh⟩; rwa [← List.ofFn_injective hy],fun hx => ⟨x,rfl,hx⟩⟩
  refine ⟨B,fun x y hy => Or.imp (hb _).mpr (hb _).mpr (he _ _ hy),?_⟩
  have h₁ (x : W A M) : (D.law M).p x = (D.law M).p (τ x) := by
    by_cases hx : τ x = x
    · rw [hx]
    exact (hp _ hx).1
  have h₂ (x : W A M) : D.L x = D.L (τ x) := by
    by_cases hx : τ x = x
    · rw [hx]
    exact (hp _ hx).2.1
  exact (mean_mono _ (fun x => mark_mono (fun hx => (hp _ ((hb x).mp hx)).2))).trans
    (h τ hf h₁ h₂)

end SIFS

end SimilarityDimension
