import PlanarStar.Chamber
open Real
noncomputable section
namespace PlanarStar
open Panel
set_option maxHeartbeats 1200000
set_option maxRecDepth 1400

/-- Coordinates of the positive octant used in the certificate. -/
def site (a b c : ℝ) : Site :=
  ⟨tan (a/2)/(tan (b/2)-tan (a/2)),
   (1-tan (c/2))/(tan (c/2)-tan (b/2)),
   tan (b/2)/(1-tan (b/2)),radix⟩

lemma Inside.positive {a b c : ℝ} (h : Inside a b c) :
    0 < (site a b c).u ∧ 0 < (site a b c).v ∧ 0 < (site a b c).t := by
  obtain ⟨hx,hxy,hyz,hz⟩ := h.tan_chain
  exact ⟨div_pos hx (sub_pos.mpr hxy),div_pos (sub_pos.mpr hz) (sub_pos.mpr hyz),
    div_pos (hx.trans hxy) (sub_pos.mpr (hyz.trans hz))⟩

lemma Inside.ratios {a b c : ℝ} (h : Inside a b c) :
    let p := site a b c
    Poly.nx.real p = Poly.dx.real p*tan (a/2) ∧
    Poly.ny.real p = Poly.dy.real p*tan (b/2) ∧
    Poly.nz.real p = Poly.dz.real p*tan (c/2) := by
  obtain ⟨hx,hxy,hyz,hz⟩ := h.tan_chain
  have hu := sub_pos.mpr hxy
  have hv := sub_pos.mpr hyz
  have ht := sub_pos.mpr (hyz.trans hz)
  dsimp only
  simp only [Poly.nx,Poly.ny,Poly.nz,Poly.dx,Poly.dy,Poly.dz,Poly.real_add,Poly.real_mul,num1]
  have e (p : Site) : Poly.u.real p = p.u := rfl
  have f (p : Site) : Poly.v.real p = p.v := rfl
  have g (p : Site) : Poly.t.real p = p.t := rfl
  simp only [e,f,g,site]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

lemma direction_scale {d n r : ℝ} (hr : 0 < r) (hr' : r < π/2)
    (hn : n = d * tan (r/2)) :
    d*d - n*n = (d*d+n*n)*cos r ∧ 2*d*n = (d*d+n*n)*sin r := by
  have hc := cos_pos_of_mem_Ioo (show r/2 ∈ Set.Ioo (-(π/2)) (π/2) from
      ⟨by linarith,by linarith⟩)
  have hcos : cos r = cos (r/2)^2 - sin (r/2)^2 := by
    rw [← cos_two_mul', show 2*(r/2) = r by ring]
  have hsin : sin r = 2*sin (r/2)*cos (r/2) := by
    rw [← sin_two_mul,show 2*(r/2) = r by ring]
  have he : d*d+n*n = d^2/cos (r/2)^2 := by
    rw [hn,tan_eq_sin_div_cos]
    field_simp
    linear_combination d^2 * sin_sq_add_cos_sq (r/2)
  rw [he,hn,tan_eq_sin_div_cos,hcos,hsin]
  constructor <;> field_simp

structure Chart (p : Site) (a b c : ℝ) : Prop where
  pos : ∀ i : Fin 4, 0 < (table p).r i
  left : ∀ i : Fin 4, (Poly.c₁ i).real p = (table p).r i * cos (half a b c i)
  right : ∀ i : Fin 4, (Poly.c₂ i).real p = (table p).r i * sin (half a b c i)


lemma Inside.chart {a b c : ℝ} (h : Inside a b c) : Chart (site a b c) a b c := by
  let p := site a b c
  obtain ⟨ha,hb,hc⟩ := h.ratios
  have ea := direction_scale h.a0 (h.ab.trans (h.bc.trans h.cp)) ha
  have eb := direction_scale (h.a0.trans h.ab) (h.bc.trans h.cp) hb
  have ec := direction_scale (h.a0.trans (h.ab.trans h.bc)) h.cp hc
  have ep : 0 < Poly.t.real p := h.positive.2.2
  have eu : 0 < Poly.u.real p := h.positive.1
  have ev : 0 < Poly.v.real p := h.positive.2.1
  change Chart p a b c
  constructor
  · intro i
    fin_cases i <;> norm_num [table,Poly.r,Poly.sq,Poly.dx,Poly.dy,Poly.dz,Poly.nx,Poly.ny,Poly.nz] <;>
      positivity
  · intro i
    fin_cases i <;> norm_num [half,table,Poly.r,Poly.c₁,Poly.sq,Poly.cx,Poly.cz,Poly.sy,cos_add]
    · exact ea.1
    · exact ec.1
    · simpa [p] using congrArg Neg.neg eb.2
  · intro i
    fin_cases i <;> norm_num [half,table,Poly.r,Poly.c₂,Poly.sq,Poly.sx,Poly.sz,Poly.cy,sin_add]
    · exact ea.2
    · exact ec.2
    · exact eb.1

end PlanarStar
