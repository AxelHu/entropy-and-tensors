import AdditiveGrowth.Metric

/-! Metric expansion for arbitrary first summands and progression-free second summands. -/

noncomputable section
namespace AdditiveGrowth
open Finset
open scoped Classical Pointwise

open Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def expands (Y : Set E) : Prop :=
  ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ (A B U : Finset E) (s : ℝ),
    0 < s → A.Nonempty → B.Nonempty → separated A s → separated B s → ↑B ⊆ Y →
      closeTo (B+A) U s → (#B:ℝ)*(#A:ℝ)^c ≤ C * #U

theorem avoids.expands {Y : Set E} {m : ℕ} {ε : ℝ} (he : 0 < ε) (hy : avoids Y m ε) :
    expands Y := by
  obtain ⟨c,hc,hg⟩ := scale_growth (E := E) m (half_pos he)
  obtain ⟨C,hC,hbudget⟩ := budget E he
  refine ⟨c,hc,(((C*2:ℕ)^finrank ℝ E : ℕ):ℝ),by positivity,?_⟩
  intro A B U s hs ha hb hsa hsb hBY hu
  have hp : closeTo (B + ∑ _ ∈ ({0}:Finset ℕ), A) U s := by simpa using hu
  obtain ⟨f,hf,_,hpack⟩ := hbudget ({0}:Finset ℕ) (fun _ => A) B U s hs hp
  have hs' := fun x => (hf x).1
  have h₁ := hsb.image hs hs'
  have h₂ := hsa.image hs hs'
  have h₃ : closeTo (B.image f) Y (ε*s/16) := by
    intro x hx
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hx
    exact ⟨y,hBY hy',(hf y).2⟩
  have hr := h₃.rejects (ρ:=s/2) hy he (by nlinarith)
  have hh := hg (s/2) _ _ (ha.image f) (hb.image f) h₂.1 hr
  rw [h₁.2,h₂.2] at hh
  rw [sum_singleton,card_singleton] at hpack
  refine hh.trans ?_
  rw [mul_comm]
  exact_mod_cast hpack

end AdditiveGrowth
