import PlanarStar.Form

open Finset
noncomputable section
namespace PlanarStar
open Panel
set_option maxHeartbeats 850000
namespace Scene
variable {S : Scene}

lemma Semi.annihilate (hs : S.Symmetric) (hp : S.Semi) {y : State}
    (hy : S.form y y = 0) (w : State) : S.form y w = 0 := by
  let t := S.form w w+1
  let u := -S.form y w
  have h := hp (t • y + u • w)
  rw [form_add,form_scale,form_scale,form_sym _ hs _ y,form_sym _ hs _ w,
    form_add,form_add,form_scale,form_scale,form_scale,form_scale,
    form_sym _ hs w y,hy] at h
  unfold t u at h
  nlinarith [mul_nonneg (hp w) (sq_nonneg (S.form y w))]

lemma Semi.critical (hs : S.Symmetric) (hp : S.Semi) {y : State}
    (hy : S.form y y = 0) : S.Critical (S.values y) y.2 := by
  have he (i j : Fin 4) : S.values (Pi.single i 1,0) j = S.K i j := by
    simp only [values,eval,proj,Pi.zero_apply,mul_zero,sum_const_zero,sub_zero]
    rw [hs i j]
    simp [Pi.single_apply]
  have hz (k : Fin 2) (i : Fin 4) :
      S.values (0,Pi.single k 1) i = -(2/3)*S.X i k := by
    fin_cases k <;> simp [values,eval,proj,Pi.single_apply]
  constructor
  · intro i
    have h := hp.annihilate hs hy (Pi.single i 1,0)
    rw [form,response] at h
    simp only [he,Pi.zero_apply,zero_mul,sum_const_zero,mul_zero,add_zero] at h
    simp [Pi.single_apply] at h
    rw [values,sub_add_cancel]
    linarith
  · intro k
    have h := hp.annihilate hs hy (0,Pi.single k 1)
    rw [form,response] at h
    simp only [hz,Pi.zero_apply,zero_mul,sum_const_zero,mul_zero,zero_add,
      mul_assoc,← mul_sum] at h
    fin_cases k <;> simp [Pi.single_apply] at h ⊢ <;> linarith

end Scene

lemma Inside.strong {a b c : ℝ} (h : Inside a b c) (hp : (scene a b c).Semi) :
    (scene a b c).Strong := by
  let S := scene a b c
  intro y hy
  by_contra! hn
  have he := le_antisymm hn (hp y)
  obtain ⟨hf,hz⟩ := h.zero (hp.critical (scene_symmetric a b c) he)
  have hh (i : Fin 4) : S.eval y.1 i = 0 := by
    have hfi : S.values y i = 0 := congrFun hf i
    simpa [Scene.values,hz,Scene.proj] using hfi
  have ha : y.1 = 0 := by
    by_contra ha
    have hn := gram_G_pos (angles a b c) y.1 h.light ha
    have hq : gram G (angles a b c) y.1 = 0 := by
      calc
        _ = ∑ i,y.1 i*S.eval y.1 i := by
          simp only [gram,Scene.eval,mul_sum]
          apply sum_congr rfl;intro i _
          apply sum_congr rfl;intro j _
          change _ = y.1 i*(G (angles a b c i) (angles a b c j)*y.1 j)
          ring
        _ = 0 := by simp [hh]
    linarith
  exact hy (Prod.ext ha hz)

end PlanarStar
