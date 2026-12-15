import PlanarStar.Geometric
open Real Finset
noncomputable section
namespace PlanarStar
open Panel
set_option maxHeartbeats 1100000

namespace Chart
variable {p : Site} {a b c : ℝ} (h : Chart p a b c)
include h

lemma parts :
    Poly.sz.real p = (table p).r 2*sin c ∧ Poly.cz.real p = (table p).r 2*cos c ∧
    Poly.sy.real p = (table p).r 3*sin b ∧ Poly.cy.real p = (table p).r 3*cos b := by
  have hr : (0-Poly.sy).real p = (table p).r 3*cos (π/2+b) := h.left 3
  have hl : Poly.cy.real p = (table p).r 3*sin (π/2+b) := h.right 3
  refine ⟨h.right 2,h.left 2,?_,?_⟩
  · rw [Poly.real_sub,num0,cos_add,cos_pi_div_two,sin_pi_div_two] at hr
    linarith
  · rw [sin_add,cos_pi_div_two,sin_pi_div_two] at hl
    linarith

lemma total : (table p).H = (table p).r 2 ^ 2*(table p).r 3 ^ 2 * denom b c := by
  obtain ⟨hs,hc,hs',hc'⟩ := h.parts
  change Poly.H.real p = _
  simp only [Poly.H,Poly.real_add,Poly.real_mul,num2,hs,hc,hs',hc',denom,cos_sub]
  ring

lemma mass (ht : Inside a b c) (i : Fin 3) :
    (table p).o i.succ*(table p).r i.succ^2 = (table p).H*(scene a b c).w i := by
  have hd := ht.den
  obtain ⟨hs,hc,hs',hc'⟩ := h.parts
  have hr : (table p).r 1 = 1 := num1 p
  change (Poly.o i.succ).real p*(table p).r i.succ^2 = (table p).H*masses b c i
  rw [h.total,masses, mul_assoc, mul_div_cancel₀ _ hd.ne']
  fin_cases i <;> norm_num [Poly.o,hs,hc,hs',hc',hr,cos_sub,sin_sub] <;> ring

lemma mean_length (ht : Inside a b c) :
    Poly.J.real p = (table p).H*(table p).r 0*(scene a b c).m := by
  let D := table p
  let S := scene a b c
  have eq (i : Fin 3) : D.o i.succ * D.r i.succ * D.e i.succ =
      D.H*D.r 0*(S.w i*S.l i) := by
    rw [show D.e i.succ=D.r 0*D.r i.succ*S.l i from h.edge ht i]
    calc
      _ = (D.o i.succ*D.r i.succ^2)*(D.r 0*S.l i) := by ring
      _ = _ := by rw [h.mass ht];ring
  change D.o 1*D.r 1*D.e 1+D.o 2*D.r 2*D.e 2+D.o 3*D.r 3*D.e 3 =
    D.H * D.r 0*S.m
  rw [Scene.m,mul_sum]
  simp_rw [← eq,Fin.sum_univ_succ]
  simp [add_assoc]

lemma scales (ht : Inside a b c) : (table p).Scales (scene a b c) := by
  refine ⟨h.pos,ht.edges,?_,?_,num1 p,h.mass ht,h.dir,h.kernel ht,h.edge ht,h.offset ht⟩
  · have he : (table p).A = 395*(table p).r 0*(table p).H-176*Poly.J.real p := by
      simp only [table,Poly.A,Poly.real_mul,Poly.real_sub,num395,num176]
    rw [he,h.mean_length ht,Scene.A];ring
  · have he : (table p).B = 36*(table p).r 0*(table p).H-11*Poly.J.real p := by
      simp only [table,Poly.B,Poly.real_mul,Poly.real_sub,num36,num11]
    rw [he,h.mean_length ht,Scene.B];ring

end Chart

lemma Inside.zero {a b c : ℝ} (h : Inside a b c) {f : Vec 4} {z : Vec 2}
    (hc : (scene a b c).Critical f z) : f = 0 ∧ z = 0 :=
  nonsingular h.positive.1 h.positive.2.1 h.positive.2.2 rfl (h.chart.scales h) hc

end PlanarStar
