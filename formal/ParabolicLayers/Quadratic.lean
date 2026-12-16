import ParabolicLayers.Support

/-! Nine test points in almost every orbit rule out every nonzero quadratic polynomial. -/

noncomputable section
namespace ParabolicLayers
open Finset Metric MeasureTheory Filter Topology
open scoped Classical

def polynomial (A B C D E F : ℝ) (p : Plane) :=
  A*p.1^2 + B*p.1*p.2 + C*p.2^2 + D*p.1 + E*p.2 + F

lemma polynomial_cont (A B C D E F : ℝ) : Continuous (polynomial A B C D E F) := by
  unfold polynomial
  fun_prop

lemma vertical_test {A B C D E F x y : ℝ}
    (h₀ : polynomial A B C D E F (x,y) = 0)
    (h₁ : polynomial A B C D E F (x,y+1/40) = 0)
    (h₂ : polynomial A B C D E F (x,y+1/10) = 0) :
    C = 0 ∧ B*x+E = 0 ∧ A*x^2+D*x+F = 0 := by
  dsimp [polynomial] at h₀ h₁ h₂
  have hc : C = 0 := by linear_combination 400/3 * h₂ - 1600/3 * h₁ + 400 * h₀
  subst C
  have hb : B*x+E = 0 := by linear_combination 10*h₂ - 10*h₀
  exact ⟨rfl,hb,by linear_combination h₀ - y*hb⟩

lemma grid_point (p : Plane) (i j k l : Bool) :
    branch (i,false,k) (branch (j,false,l) p) =
      bend (p.1/4 + bit j/20 + bit i/10, (straight p).2/16 + bit l/40 + bit k/10) := by
  conv_lhs => rw [←bend_straight p,branch_bend,branch_bend]
  congr 1
  ext <;> dsimp [u,v,straight,bit] <;> ring

lemma grid_test {A B C D E F : ℝ} {p : Plane}
    (h : ∀ d e, polynomial A B C D E F (branch d (branch e p)) = 0)
    (i j : Bool) :
    let x := p.1/4 + bit j/20 + bit i/10
    C = 0 ∧ B*x+E = 0 ∧ A*x^2+D*x+F = 0 := by
  have hg (k l : Bool) := h (i,false,k) (j,false,l)
  simp only [grid_point,bend] at hg
  apply vertical_test (y:=(straight p).2/16+(p.1/4+bit j/20+bit i/10)^2)
  · simpa [bit] using hg false false
  · simpa [bit,add_assoc,add_comm,add_left_comm] using hg false true
  · simpa [bit,add_assoc,add_comm,add_left_comm] using hg true false

theorem no_quad (A B C D E F : ℝ)
    (h : ∀ᵐ p ∂μ, polynomial A B C D E F p = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 ∧ E = 0 ∧ F = 0 := by
  have hm : MeasurableSet {p | polynomial A B C D E F p = 0} :=
    (isClosed_eq (polynomial_cont _ _ _ _ _ _) continuous_const).measurableSet
  have hg : ∀ᵐ p ∂μ, ∀ d e, polynomial A B C D E F (branch d (branch e p)) = 0 :=
    ae_all_iff.mpr fun d => ae_all_iff.mpr fun e =>
      propagate ((branch_cont d).measurable hm) (propagate hm h d) e
  obtain ⟨p,hp⟩ := hg.exists
  have h₀ := grid_test hp false false
  have h₁ := grid_test hp false true
  have h₂ := grid_test hp true false
  norm_num [bit] at h₀ h₁ h₂
  have ha : A = 0 := by linarith
  subst A
  have hb : B = 0 := by linarith
  subst B
  have hd : D = 0 := by linarith
  subst D
  exact ⟨rfl,rfl,h₀.1,rfl,by linarith,by linarith⟩

end ParabolicLayers
