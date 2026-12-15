import BilinearExplosion.Endpoint

noncomputable section
namespace BilinearExplosion.Peak

variable {l β d g h x y s F b k K u v z φ a A C ν H R : ℝ}

open Finset
open scoped Classical
variable {D : Finset ℝ} {n : ℝ → ℕ} {κ : ℝ → ℝ}
variable (p : Profile l β d s D n κ F b k K φ)
include p

theorem Profile.ceiling : φ ≤ best l β := by
  by_contra! h
  obtain ⟨_,_,hF,hk⟩ := p.maximizer h.le
  have hb : φ ≤ base l β d := by simpa [hk,hF,scalarTerm] using p.primal
  have hl : 2 ≤ l := by rcases p.width with a|a|a|a <;> linarith
  have hβ : β ≤ 1 := by rcases p.parity with a|a <;> linarith
  exact h.not_ge (hb.trans (sharp_base hl hβ))

lemma Profile.small (hφ : best l β ≤ φ) : 2*l*d ≤ 1 := by
  have hl : 2 ≤ l := by rcases p.width with a|a|a|a <;> linarith
  have hβ : β ≤ 1 := by rcases p.parity with a|a <;> linarith
  have hd := (p.maximizer hφ).1
  rw [centre,eq_div_iff (by linarith : 2*(l+1-β) ≠ 0)] at hd
  nlinarith only [hd,hβ,mul_nonneg p.nonneg (sub_nonneg.mpr hβ)]

/-- A uniform strictly negative coefficient for the rank correction at
every maximizing profile. In particular finite positive ranks cost in the
linear, not just the quadratic, scale. -/
theorem Profile.derivative (hφ : best l β ≤ φ) (hx : x ∈ D) :
    (2*l-2*β-1)/2*(d+1-x)+d-(l-1)/2 ≤ -(1/4) := by
  obtain ⟨hd,he,_⟩ := p.maximizer hφ
  have h₂ := sub_nonneg.mpr (p.upper _ hx)
  rw [he,mem_singleton] at hx
  rcases p.width with ⟨hl,hβ⟩|hh
  · have : d = 1/10 := by norm_num [hl,hβ,centre] at hd; linarith
    norm_num [hl,hβ,hx,p.mass,this]
  have hl : 3 ≤ l := by rcases hh with a|a|a <;> linarith
  have hb : 1/2 ≤ β := by rcases p.parity with a|a <;> linarith
  have h₁ : l*(1-x) = d := by
    rw [hx]
    linarith [p.mass,mul_div_cancel₀ s (show l ≠ 0 by linarith)]
  have h₃ := p.small hφ
  nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (add_nonneg p.nonneg h₂),
    h₁,h₃,h₂,p.nonneg,mul_nonneg (sub_nonneg.mpr hl) p.nonneg,hl]


end BilinearExplosion.Peak
end
