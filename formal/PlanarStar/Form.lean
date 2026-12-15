import PlanarStar.Scaling

/-! Pulling the test back to four coefficients and a vector. -/
noncomputable section
namespace PlanarStar
open Panel Finset
set_option maxHeartbeats 1600000

abbrev State := Vec 4 × Vec 2

namespace Scene
variable (S : Scene)

def eval (a : Vec 4) (i : Fin 4) := ∑ j, S.K i j*a j
def values (y : State) (i : Fin 4) := S.eval y.1 i - 2/3*S.proj y.2 i

def response (f : Vec 4) (z : Vec 2) (g : Vec 4) (v : Vec 2) :=
  -(∑ i, g i*S.charge f z i) + ∑ k,v k*S.spring f k

def form (y w : State) :=
  S.A * (∑ i, w.1 i * S.eval y.1 i) + S.B * (∑ k, w.2 k * y.2 k) +
  S.response (S.values y) y.2 (S.values w) w.2

def Symmetric := ∀ i j, S.K i j = S.K j i
def Semi := ∀ y, 0 ≤ S.form y y
def Strong := ∀ y, y ≠ 0 → 0 < S.form y y

lemma response_sym (f g : Vec 4) (z v : Vec 2) :
    S.response f z g v = S.response g v f z := by
  simp only [response,charge,head,tail,spring,gap,proj,Fin.sum_univ_succ,
    Fin.cons_zero,Fin.cons_succ,Finset.univ_eq_empty,Finset.sum_empty]
  ring

lemma form_sym (h : S.Symmetric) (y w : State) : S.form y w = S.form w y := by
  have he : (∑ i,w.1 i*S.eval y.1 i) = ∑ i,y.1 i*S.eval w.1 i := by
    simp only [eval,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    rw [h];ring
  have hz : (∑ k,w.2 k*y.2 k) = ∑ k,y.2 k*w.2 k := by
    apply sum_congr rfl;intro k _;ring
  rw [form,form,he,hz,response_sym]

lemma form_add (y w v : State) :
    S.form y (w+v) = S.form y w+S.form y v := by
  have he (i : Fin 4) : S.values (w+v) i = S.values w i+S.values v i := by
    simp only [values,eval,proj,Prod.fst_add,Prod.snd_add,Pi.add_apply,mul_add,sum_add_distrib]
    ring
  simp only [form,response,he,Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,sum_add_distrib]
  ring

lemma form_scale (t : ℝ) (y w : State) :
    S.form y (t • w) = t*S.form y w := by
  have he (i : Fin 4) : S.values (t • w) i = t*S.values w i := by
    simp only [values,eval,proj,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,mul_sum]
    simp only [mul_left_comm _ t,← mul_sum]
    ring
  simp only [form,response,he,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
    mul_assoc,← mul_sum]
  ring

lemma form_zero : S.form 0 0 = 0 := by simp [form,response,values,eval,proj]

lemma Strong.semi {S : Scene} (h : S.Strong) : S.Semi := by
  intro y
  by_cases he : y=0
  · rw [he,form_zero]
  · exact (h y he).le

end Scene

lemma scene_symmetric (a b c : ℝ) : (scene a b c).Symmetric := fun _ _ => G_comm _ _

end PlanarStar
