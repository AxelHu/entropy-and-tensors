import BilinearExplosion.Compress

noncomputable section
namespace BilinearExplosion.Peak

variable {l β d g h x y s F b k K u v z φ a A C ν H R : ℝ}

open Finset
open scoped Classical
variable {D : Finset ℝ} {n : ℝ → ℕ} {κ : ℝ → ℝ}

lemma two_square (hl : 3 ≤ l) (hr : h = 1 ∨ h = l-1) (he : s = h*x+(l-h)*y) :
    h*(x-s/l)^2 + (l-h)*(y-s/l)^2 = (l-1)*(x-y)^2/l := by
  have hne : l ≠ 0 := by linarith
  subst s
  rcases hr with hh|hh <;> rw [hh] <;> field_simp <;> ring

variable (p : Profile l 1 d s D n κ F b k K φ) (hφ : best l 1 ≤ φ)
  (he : D = {x,y}) (ho : y < x) (hn : (n x:ℝ) = h)
  (hy : (n y:ℝ) = l-h) (hr : h = 1 ∨ h = l-1)

include p in
lemma Profile.even : l = 3 ∨ l = 4 ∨ 5 ≤ l := by
  rcases p.width with ⟨_,h⟩|hs
  · linarith
  exact hs

include p he ho hn hy in
lemma Profile.double :
    φ ≤ h*unit x+(l-h)*unit y-h*(l-h)*(unit x+y*(x-y)) := by
  simpa [activity,toll,debit,he,ho,ho.not_gt,ho.ne',hn,hy] using p.primary

include p he ho hn hy hr hφ in
theorem Profile.split_shape : Shape l 1 d s (x-y) h x y := by
  have hl : 3 ≤ l := by rcases p.even with a|a|a <;> linarith
  have hw := p.double he ho hn hy
  have ht : s = h*x+(l-h)*y := by simpa [he,ho.ne',hn,hy] using p.total.symm
  have hb : 1 ≤ 4*l*φ := by
    unfold best at hφ
    rw [div_le_iff₀ (by linarith : 0 < 4*(l+1-1))] at hφ
    linarith
  have hn' := mul_le_mul_of_nonneg_left hw (show 0 ≤ 4*l by linarith)
  unfold unit at hn'
  refine ⟨p.even,p.parity,p.nonneg,p.mass,p.enough,hr,ht,
    p.lower y (by simp [he]),p.upper x (by simp [he]),rfl,sub_nonneg.mpr ho.le,
    Or.inr ⟨rfl,?_,?_⟩⟩
  · intro h₁; rw [h₁] at hn'; linarith
  intro h₁; rw [h₁] at hn'; linarith


end BilinearExplosion.Peak
end
