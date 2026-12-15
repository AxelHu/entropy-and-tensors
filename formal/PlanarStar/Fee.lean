import PlanarStar.Lift

open Real Finset
noncomputable section
namespace PlanarStar
open Panel
set_option maxHeartbeats 1500000

def bill (D Z l k f g u v : ℝ) :=
  (395/264-2*l/3)*D + (18/11-l/2)*Z -
   (4/5*((f-g)^2/l) + (443/13200)*f^2 - (6037/13200)*g^2 +
    2*(l/5+k/10)*f*g - 2*(f*u/3 + g*v/6))

def dot (z : Vec 2) (t : ℝ) := ∑ k, ray t k * z k
def normSq (z : Vec 2) := ∑ k,z k*z k
def fee (D Z : ℝ) (f z : ℝ → ℝ) (x y : ℝ) :=
  bill D Z (chord y x) (G y x) (f x) (f y) (z x) (z y)

lemma bill_eq (D Z l k f g u v : ℝ) :
    bill D Z l k f g u v =
    (L-5/8-(2/3)*(l-L))*D + (1-(l-L)/2)*Z -
    (4/5*((f-g)^2/l+l*f*g/2-L*f^2/2)+(f^2-g^2)/2 -
      2*(f*u/3+g*v/6)+1/10*((f^2+g^2)*(H-28/33)+2*f*g*k)) := by
  unfold bill L H
  ring

lemma mass_one {b c : ℝ} (h : denom b c ≠ 0) : ∑ i, masses b c i = 1 := by
  simp [masses,Fin.sum_univ_succ,← add_div]
  rw [div_eq_iff h,one_mul,denom,sin_sub,cos_sub]
  linear_combination -(sin c * cos c) * sin_sq_add_cos_sq b -
      (sin b * cos b) * sin_sq_add_cos_sq c

lemma Inside.mp {a b c : ℝ} (h : Inside a b c) (i : Fin 3) : 0 ≤ masses b c i := by
  have hd := h.den
  rcases h with ⟨ha,hb,hc,hp⟩
  have h₁ := sin_pos_of_pos_of_lt_pi (by linarith : 0 < c) (by linarith)
  have h₂ := sin_pos_of_pos_of_lt_pi (by linarith : 0 < b) (by linarith)
  have h₃ := sin_pos_of_pos_of_lt_pi (by linarith : 0 < c-b) (by linarith)
  have h₄ := cos_pos_of_mem_Ioo (show b ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith,by linarith⟩)
  have h₅ := cos_pos_of_mem_Ioo (show c-b ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith,by linarith⟩)
  have h₆ := cos_pos_of_mem_Ioo (show c ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith,by linarith⟩)
  fin_cases i <;> norm_num [masses] <;> positivity

lemma Inside.Apos {a b c : ℝ} (h : Inside a b c) : 0 < (scene a b c).A := by
  have hm : (scene a b c).m ≤ 2 := by
    calc
      _ ≤ ∑ i, masses b c i*2 := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (chord_bounds _ _).2 (h.mp i)
      _ = 2 := by rw [← sum_mul,mass_one h.den.ne',one_mul]
  rw [Scene.A]
  linarith

lemma Scene.bill_form (S : Scene) (D : ℝ) (f : Vec 4) (z : Vec 2)
    (hm : ∑ i, S.w i = 1) :
    S.A*D + S.B*normSq z + S.response f z f z =
      ∑ i : Fin 3, S.w i * bill D (normSq z) (S.l i) (S.K 0 i.succ)
        (f i.succ) (f 0) (S.proj z i.succ) (S.proj z 0) := by
  change (395/264-2/3*S.m)*D + (18/11-S.m/2)*normSq z + S.response f z f z = _
  symm
  have he := congrArg (fun t : ℝ => t*((395/264)*D+(18/11)*normSq z+
    6037/13200*(f 0)^2+f 0*S.proj z 0/3)) hm
  simp only [m,normSq,response,charge,head,tail,spring,gap,proj,cross,bill,Fin.sum_univ_succ,
    Fin.cons_zero,Fin.cons_succ,Finset.univ_eq_empty,Finset.sum_empty] at he ⊢
  linear_combination he

end PlanarStar
