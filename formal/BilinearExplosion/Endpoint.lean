import BilinearExplosion.Assemble
import BilinearExplosion.TriplePeak

noncomputable section
namespace BilinearExplosion.Peak

variable {l β d g h x y s F b k K u v z φ a A C ν H R : ℝ}

open Finset
open scoped Classical
variable {D : Finset ℝ} {n : ℝ → ℕ} {κ : ℝ → ℝ}
variable (p : Profile l β d s D n κ F b k K φ)
include p

lemma Profile.flat_witness (hφ : best l β ≤ φ) :
    ∃ u v, Witnesses l β d s 0 1 (s/l) (s/l) F b k K u v φ := by
  have he := p.flat hφ
  have hl : 2 ≤ l := by rcases p.width with a|a|a|a <;> linarith
  have hl₀ : 0 < l := by linarith
  have hx : s/l ∈ D := by simp [he]
  have hn : (n (s/l):ℝ) = l := by simpa [he] using p.length
  have h₁ := p.rank0 _ hx
  have h₂ := p.rank1 _ hx
  rw [hn,mul_div_cancel₀ _ hl₀.ne'] at h₂
  have h₃ : κ (s/l)/l ≤ s/l := div_le_div_of_nonneg_right h₂ hl₀.le
  refine ⟨κ (s/l)/l,κ (s/l)-κ (s/l)/l,p.F0,p.k0,p.K0,p.K1,?_,p.scalar _ hx,
    div_nonneg h₁ hl₀.le,?_,by linarith,?_,?_,?_,p.primal,p.dual⟩
  · have hv : 2*F ≤ (l+1)*d^2/l := by simpa [he] using p.variance
    rw [cap]
    field_simp at hv ⊢
    linarith
  · have h := mul_nonneg (show 0 ≤ l-1 by linarith) h₁
    field_simp
    linarith
  · have h := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ l-1 by linarith)
    field_simp
    linarith
  · have h : κ (s/l) ≤ K := by simpa [he] using p.rank
    linarith
  have h : 2*b ≤ s/l*κ (s/l) := by simpa [he] using p.joint
  linarith

theorem Profile.maximizer (hφ : best l β ≤ φ) :
    d = centre l β ∧ D = {s/l} ∧ F = 0 ∧ k = 0 := by
  have he := p.flat hφ
  obtain ⟨u,v,w⟩ := p.flat_witness hφ
  rcases p.width with ⟨rfl,rfl⟩|hh
  · obtain ⟨hd,hF,hk⟩ := triple_peak w p.mass p.enough p.nonneg hφ
    exact ⟨hd,he,hF,hk⟩
  have hl : 3 ≤ l := by rcases hh with a|a|a <;> linarith
  have hx : s/l ∈ D := by simp [he]
  have ht : s = 1*(s/l)+(l-1)*(s/l) := by
    have h := mul_div_cancel₀ s (show l ≠ 0 by linarith)
    linarith
  have sh : Shape l β d s 0 1 (s/l) (s/l) :=
    ⟨hh,p.parity,p.nonneg,p.mass,p.enough,Or.inl rfl,ht,p.lower _ hx,
      p.upper _ hx,by ring,le_rfl,Or.inl rfl⟩
  obtain ⟨hd,_,hF,hk⟩ := peak sh w hφ
  exact ⟨hd,he,hF,hk⟩


end BilinearExplosion.Peak
end
