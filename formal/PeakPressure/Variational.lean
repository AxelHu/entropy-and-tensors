import PeakPressure.Gibbs

/-! Below the trivial transverse strip ceiling both pressure tests are necessary. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

def score (A B h d : ℝ) : ℝ :=
  if B ≤ A then min (h/B) (1+(h-B)/A) else (h+d*(B-A))/B

theorem slow_cap {A B : ℝ} (hb : 0 < B) (hA : B ≤ A) (h s : ℝ) :
    min (h/B) (1+(h-B)/A) ≤ s ↔ h ≤ if 1 ≤ s then (s-1)*A+B else s*B := by
  have ha := lt_of_lt_of_le hb hA
  rw [min_le_iff, div_le_iff₀ hb, add_comm 1, ← le_sub_iff_add_le, div_le_iff₀ ha]
  split
  · rename_i hs
    have h₁ := mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hs)
    constructor
    · rintro (hx|hx) <;> linarith
    · exact fun hx => Or.inr (by linarith)
  · rename_i hs
    have h₁ := mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr (le_of_not_ge hs))
    constructor
    · rintro (hx|hx) <;> linarith
    · exact fun hx => Or.inl hx

theorem cap {A B h d s : ℝ} (hb : 0 < B) (hd : 0 ≤ d) (hs : s ≤ 1+d) :
    score A B h d ≤ s ↔
    h ≤ (if 1 ≤ s then (s-1)*A+B else s*B) ∧ h ≤ d*A+(s-d)*B := by
  have he := price_order s d hd hs A B
  unfold score
  by_cases g : B ≤ A
  · rw [if_pos g, slow_cap hb g]
    exact ⟨fun hu => ⟨hu,hu.trans (he.1 g)⟩, fun hu => hu.1⟩
  · rw [if_neg g, div_le_iff₀ hb]
    constructor
    · intro hn
      have hm : h ≤ d*A+(s-d)*B := by linarith
      exact ⟨hm.trans (he.2 (le_of_not_ge g)),hm⟩
    · intro hu; linarith [hu.2]

variable [Fintype ι]

theorem variational {a b : ι → ℝ} {s d : ℝ} (hb : ∀ i, 0 < b i)
    (hd : 0 ≤ d) (hs : s ≤ 1+d) :
    (∀ p : Law ι, score (p.avg a) (p.avg b) p.entropy d ≤ s) ↔
      (∑ i, dy (-front a b s i) ≤ 1) ∧ (∑ i, dy (-back a b s d i) ≤ 1) := by
  rw [← law_test, ← law_test, ← forall_and]
  apply forall_congr'
  intro p
  rw [Law.avg_front, Law.avg_back]
  exact cap (p.avg_pos hb) hd hs

theorem charge_bound {a b : ι → ℝ} {s d : ℝ} (hb : ∀ i, 0 < b i)
    (hf : ∑ i, dy (-front a b s i) ≤ 1)
    (hg : ∑ i, dy (-back a b s d i) ≤ 1) (p : Law ι) :
    score (p.avg a) (p.avg b) p.entropy d ≤ s := by
  unfold score
  split
  · rename_i hle
    rw [slow_cap (p.avg_pos hb) hle, ← Law.avg_front]
    exact gibbs hf _
  · have hu := gibbs hg p
    rw [Law.avg_back] at hu
    rw [div_le_iff₀ (p.avg_pos hb)]
    linarith

end PeakPressure
