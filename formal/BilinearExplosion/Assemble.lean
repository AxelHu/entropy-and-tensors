import BilinearExplosion.SplitShape
import BilinearExplosion.ScalarPeak
import BilinearExplosion.DualPeak

noncomputable section
namespace BilinearExplosion.Peak

variable {l β d g h x y s F b k K u v z φ a A C ν H R : ℝ}

open Finset
open scoped Classical
variable {D : Finset ℝ} {n : ℝ → ℕ} {κ : ℝ → ℝ}

theorem peak (p : Shape l β d s g h x y) (w : Witnesses l β d s g h x y F b k K u v φ)
    (hφ : best l β ≤ φ) : d = centre l β ∧ g = 0 ∧ F = 0 ∧ k = 0 := by
  rcases le_total d ((l+1)/4) with hh|hh
  · exact scalar_peak p w hφ hh
  exact (dual_peak p w hφ hh).elim

lemma Profile.no_pair (p : Profile l 1 d s D n κ F b k K φ) (hφ : best l 1 ≤ φ)
    (he : D = {x,y}) (ho : y < x) (hn : (n x:ℝ) = h)
    (hy : (n y:ℝ) = l-h) (hr : h = 1 ∨ h = l-1) : False := by
  have sh := p.split_shape hφ he ho hn hy hr
  have hl := sh.large
  have hx : x ∈ D := by simp [he]
  have hv : y ∈ D := by simp [he]
  have w : Witnesses l 1 d s (x-y) h x y F b k K (κ x) (κ y) φ := by
    refine ⟨p.F0,p.k0,p.K0,p.K1,?_,p.scalar y hv,
      p.rank0 x hx,p.rank0 y hv,hn ▸ p.rank1 x hx,hy ▸ p.rank1 y hv,
      ?_,?_,p.primal,p.dual⟩
    · have h₁ := p.variance
      simp only [he,ho.ne',mem_singleton,not_false_eq_true,sum_insert,sum_singleton,
        hn,hy,two_square hl hr sh.total] at h₁
      have hz : 0 < l := by linarith
      rw [cap]
      field_simp at h₁ ⊢
      linarith
    · simpa [he,ho.ne'] using p.rank
    simpa [he,ho.ne'] using p.joint
  exact ho.ne' (sub_eq_zero.mp (peak sh w hφ).2.1)

theorem Profile.flat (p : Profile l β d s D n κ F b k K φ) (hφ : best l β ≤ φ) :
    D = {s/l} := by
  rcases p.compress hφ with ⟨x,he⟩|⟨rfl,x,y,ho,he,hh⟩
  · have hn : (n x:ℝ) = l := by simpa [he] using p.length
    have ht : l*x = s := by simpa [he,hn] using p.total
    have hl : 2 ≤ l := by rcases p.width with a|a|a|a <;> linarith
    have hx : x = s/l := (eq_div_iff (by linarith : l ≠ 0)).mpr (by linarith)
    rw [he,hx]
  rcases hh with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact (p.no_pair hφ he ho h₁ h₂ (Or.inl rfl)).elim
  exact (p.no_pair hφ he ho h₁ (by linarith) (Or.inr rfl)).elim


end BilinearExplosion.Peak
end
