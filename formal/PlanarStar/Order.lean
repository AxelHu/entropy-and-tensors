import PlanarStar.Boundary

open Real Finset
noncomputable section
namespace PlanarStar
open Panel
set_option maxHeartbeats 850000
variable {ι : Type} [Fintype ι]

lemma chord_rep {u u' v v' : ℝ} (hu : cos u = cos u') (hs : sin u = sin u')
    (hv : cos v = cos v') (hr : sin v = sin v') :
    chord u v = chord u' v' := by
  have he := chord_sq u v
  rw [cos_sub,hu,hs,hv,hr,← cos_sub,← chord_sq] at he
  exact (sq_eq_sq₀ (chord_bounds _ _).1 (chord_bounds _ _).1).mp he

lemma test_rep (x a : ι → ℝ) (z : Vec 2) {u u' v v' : ℝ}
    (hu : cos u = cos u') (hs : sin u = sin u')
    (hv : cos v = cos v') (hr : sin v = sin v') :
    test x a z u v = test x a z u' v' := by
  have he : ∀ t, chord u t = chord u' t := fun _ => chord_rep hu hs rfl rfl
  have he' : ∀ t, chord v t = chord v' t := fun _ => chord_rep hv hr rfl rfl
  unfold test fee
  rw [chord_rep hv hr hu hs,G,G,chord_rep hv hr hu hs]
  simp only [field,potential,K,dot_eq,cos_sub,hu,hs,hv,hr,he,he']

def Qualified (f : ℝ → ℝ) : Prop :=
  ∀ p q r : ℝ, 0 ≤ p → p < q → q < r → r < 2*π → r-q ≤ π → q-p ≤ π → π ≤ r-p →
    0 ≤ sin (r-q) * f p - sin (r-p) * f q + sin (q-p) * f r

theorem test_qualified (x a : ι → ℝ) (z : Vec 2) :
    Qualified (fun t => test x a z t 0) := by
  intro p q r hp hpq hqr hr hu hv hw
  by_cases hs : π ≤ q
  · have ht := shifted_three x a z false r (u:=(2*π-r)/2) (v:=(π+q-r)/2)
        (w:=(2*π+p-r)/2) (by linarith) (by linarith) (by linarith) (by linarith)
    simp only [three,shift,Bool.false_eq_true,if_false,add_zero] at ht
    rw [show 2*((2*π-r)/2)=2*π-r by ring,add_sub_cancel,
        show 2*((2*π+p-r)/2-(π+q-r)/2)=π-(q-p) by ring,sin_pi_sub,
        show 2*((π+q-r)/2)=π-(r-q) by ring,sin_pi_sub,
        show 2*((2*π+p-r)/2)=2*π-(r-p) by ring,sin_two_pi_sub,
        show r+(2*π-(r-p))=p+2*π by ring,show r+(π+(π-(r-q)))=q+2*π by ring] at ht
    have h₀ : test x a z r (2*π) = test x a z r 0 := test_rep x a z rfl rfl (by simp) (by simp)
    have h₁ (t) : test x a z (t+2*π) (2*π) = test x a z t 0 :=
      test_rep x a z (cos_add_two_pi _) (sin_add_two_pi _) (by simp) (by simp)
    rw [h₀,h₁,h₁] at ht
    linarith
  · have ht := shifted_three x a z true p (u:=p/2) (v:=(π+p-q)/2)
        (w:=(2*π+p-r)/2) (by linarith) (by linarith) (by linarith) (by linarith)
    simp only [three,shift,if_true,sub_zero] at ht
    rw [show 2*(p/2)=p by ring,sub_self,
        show 2*((2*π+p-r)/2-(π+p-q)/2)=π-(r-q) by ring,sin_pi_sub,
        show 2*((π+p-q)/2)=π-(q-p) by ring,sin_pi_sub,
        show 2*((2*π+p-r)/2)=2*π-(r-p) by ring,sin_two_pi_sub,
        show p-(2*π-(r-p))=r-2*π by ring,show p-(π+(π-(q-p)))=q-2*π by ring] at ht
    have h₁ (t : ℝ) : test x a z (t-2*π) 0 = test x a z t 0 :=
      test_rep x a z (cos_sub_two_pi _) (sin_sub_two_pi _) rfl rfl
    rw [h₁,h₁] at ht
    linarith

end PlanarStar
