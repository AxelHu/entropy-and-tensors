import ParabolicLayers.Collinearity

/-! All nonvertical affine directions satisfying the determinant identity. -/

noncomputable section
namespace ParabolicLayers
open Finset Metric MeasureTheory Filter Topology
open scoped Classical

variable {I : Type*} {a b c u v : I → ℝ}

/-- No finite family or measure is required here. The eigendirection and
fixed point hypotheses are written in coordinates. -/
theorem rigidity [Nonempty I]
    (ha : ∀ i, a i ≠ 0) (ha' : ∀ i, a i ≠ 1) (hb : ∀ i, b i ≠ 0)
    (he : ∀ x y : ℝ, (∀ i, c i*x + (b i-a i)*y = 0) → x = 0)
    (hf : ¬∃ x y : ℝ, ∀ i, a i*x+u i=x ∧ b i*y+c i*x+v i=y)
    (p q w t s r : ℝ) :
    ((∃ x y : ℝ, p*x+q*y+w ≠ 0) ∧
      ∀ i, parallel (a i) (b i) (c i) (u i) (v i) p q w t s r) ↔
      p=0 ∧ q=0 ∧ w≠0 ∧ s=0 ∧ t≠0 ∧
      ∀ i, b i=(a i)^2 ∧ c i=a i*(t/w)*u i+a i*(1-a i)*(r/w) := by
  constructor
  · rintro ⟨⟨x,y,hn⟩,h⟩
    have hq : q = 0 := by
      by_contra hq
      exact hq (he _ _ (fun i => y_test (h i) (hb i) hq))
    subst q
    have hp : p = 0 := by
      by_contra hp
      have hs : p = s := sub_eq_zero.mp (he _ _ (fun i => x_test (h i) (ha i) hp))
      subst s
      let z := -w/p
      let l := -(t*z+r)/p
      have hz : p*z+w=0 := by dsimp [z]; field_simp; ring
      have hl : t*z+p*l+r=0 := by dsimp [l]; field_simp; ring
      exact hf ⟨z,l,fun i => fixed_test (h i) (ha i) (hb i) hp hz hl⟩
    subst p
    have hw : w ≠ 0 := by simpa using hn
    have hh i := normalized (h i) hw
    have ht : t/w ≠ 0 ∨ s/w ≠ 0 := by
      by_contra! ht
      have he' := he 1 (r/w) fun i => by
        have hj := hh i 0 0
        rw [ht.1,ht.2] at hj
        linarith
      exact one_ne_zero he'
    have hall i := (classify (ha' i) (hb i) ht).mp (hh i)
    obtain ⟨i⟩ := ‹Nonempty I›
    have hh' := hall i
    exact ⟨rfl,rfl,hw,(div_eq_zero_iff.mp hh'.1).resolve_right hw,
      fun h' => hh'.2.1 (by rw [h',zero_div]),fun j => (hall j).2.2⟩
  · rintro ⟨rfl,rfl,hw,rfl,ht,h⟩
    refine ⟨⟨0,0,by simpa⟩,?_⟩
    intro i x y
    rw [(h i).1,(h i).2]
    field_simp
    ring

end ParabolicLayers
