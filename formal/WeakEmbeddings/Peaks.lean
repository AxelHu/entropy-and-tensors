import WeakEmbeddings.Boundary

/-! A purely finite selection principle for an increasing family of experiments. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

variable {Ω : Type*} {height : Ω → ℕ} {P : Ω → Prop}

def Often (height : Ω → ℕ) (P : Ω → Prop) :=
  ∀ N : ℕ, ∃ ω, N < height ω ∧ P ω

lemma peak (h : Often height P) (f : Ω → ℕ → ℝ)
    {L U η : ℝ} (hl : ∀ ω, ∀ d, L*height ω ≤ f ω d)
    (hu : ∀ ω, ∀ d, f ω d ≤ U*height ω)
    (hη : 0 < η) (D : ℕ) :
    ∃ d ≥ D, ∃ Q : Ω → Prop, Often height Q ∧ (∀ ω, Q ω → P ω) ∧
      ∀ j ≥ D, ∃ N, ∀ ω, N < height ω → Q ω → f ω j - f ω d ≤ η*height ω := by
  let S := {c : ℝ | ∃ d ≥ D, Often height (fun ω => P ω ∧ c*height ω ≤ f ω d)}
  have hb : BddAbove S := by
    refine ⟨U,?_⟩
    intro x hx
    obtain ⟨d,_,hd⟩ := hx
    obtain ⟨ω,hω,_,ht⟩ := hd 0
    exact (mul_le_mul_iff_left₀ (show 0 < (height ω : ℝ) by exact_mod_cast hω)).mp
      (ht.trans (hu ω d))
  have hn : S.Nonempty := by
    refine ⟨L,D,le_rfl,fun N => ?_⟩
    obtain ⟨ω,hω,hp⟩ := h N
    exact ⟨ω,hω,hp,hl ω D⟩
  obtain ⟨c,hc,hc'⟩ := exists_lt_of_lt_csSup hn (sub_lt_self (sSup S) hη)
  obtain ⟨d,hd,hq⟩ := hc
  refine ⟨d,hd,_,hq,fun _ h => h.1,?_⟩
  intro j hj
  by_contra! ha
  have ht : c+η ∈ S := by
    refine ⟨j,hj,fun N => ?_⟩
    obtain ⟨ω,hω,⟨hp,he⟩,hh⟩ := ha N
    exact ⟨ω,hω,hp,by linarith only [he,hh]⟩
  exact (le_csSup hb ht).not_gt (by linarith only [hc'])

end WeakEmbeddings
