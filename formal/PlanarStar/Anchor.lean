import PlanarStar.Form
open Real Finset
noncomputable section
namespace PlanarStar
open Panel
set_option maxHeartbeats 2600000
set_option maxRecDepth 3000

def α₀ := 2*arctan (1/4)
def β₀ := 2*arctan (1/2)
def γ₀ := 2*arctan (3/4)
def p₀ : Site := ⟨1,1,1,radix⟩

lemma inside₀ : Inside α₀ β₀ γ₀ := by
  unfold α₀ β₀ γ₀
  have he : arctan (3/4) < arctan 1 := arctan_strictMono (by norm_num)
  rw [arctan_one] at he
  exact ⟨by have hp : 0 < arctan (1/4) := arctan_pos.mpr (by norm_num); linarith,
     mul_lt_mul_of_pos_left (arctan_strictMono (by norm_num)) (by norm_num),
     mul_lt_mul_of_pos_left (arctan_strictMono (by norm_num)) (by norm_num),by linarith⟩

def S₀ : Scene :=
  ⟨![![161/289,240/289],![1,0],![-527/625,336/625],![7/25,-24/25]],
   ![![563/1320,-52973/381480,-6476857/47685000,13967/1907400],![-52973/381480,563/1320,11623/165000,-1073/6600],![-6476857/47685000,11623/165000,563/1320,170047/4125000],![13967/1907400,-1073/6600,170047/4125000,563/1320]],
   ![11/36,625/1404,175/702],![16/17,608/425,154/85]⟩

lemma scales₀ : (table p₀).Scales (scene α₀ β₀ γ₀) := by
  have h := inside₀.chart.scales inside₀
  have he : site α₀ β₀ γ₀ = p₀ := by
    norm_num [site,p₀,α₀,β₀,γ₀,show ∀ y : ℝ, 2*y/2 = y by intro y;ring,tan_arctan]
  rwa [he] at h

lemma identify₀ : scene α₀ β₀ γ₀ = S₀ := by
  have ht : Poly.t.real p₀ = 1 := rfl
  have hu : Poly.u.real p₀ = 1 := rfl
  have hv : Poly.v.real p₀ = 1 := rfl
  have X : (scene α₀ β₀ γ₀).X = S₀.X := by
    ext i j
    have h := scales₀.x i j
    fin_cases i <;> fin_cases j <;>
      norm_num [table,Poly.X,Poly.r,Poly.c₁,Poly.c₂,Poly.cx,Poly.sx,Poly.cy,Poly.sy,Poly.cz,Poly.sz,
        Poly.dx,Poly.nx,Poly.dy,Poly.ny,Poly.dz,Poly.nz,Poly.sq,ht,hu,hv,S₀] at h ⊢ <;> linarith
  have Q : (scene α₀ β₀ γ₀).K = S₀.K := by
    ext i j
    have h := scales₀.k i j
    fin_cases i <;> fin_cases j <;>
      norm_num [table,Poly.G,Poly.L,Poly.X,Poly.r,Poly.c₁,Poly.c₂,Poly.cx,Poly.sx,Poly.cy,Poly.sy,Poly.cz,Poly.sz,
        Poly.dx,Poly.nx,Poly.dy,Poly.ny,Poly.dz,Poly.nz,Poly.sq,ht,hu,hv,S₀] at h ⊢ <;> linarith
  have W : (scene α₀ β₀ γ₀).w = S₀.w := by
    ext i
    have h := scales₀.w i
    fin_cases i <;>
      norm_num [table,Poly.o,Poly.H,Poly.r,Poly.cy,Poly.sy,Poly.cz,Poly.sz,
        Poly.dy,Poly.ny,Poly.dz,Poly.nz,Poly.sq,ht,hv,S₀] at h ⊢ <;> linarith
  have L' : (scene α₀ β₀ γ₀).l = S₀.l := by
    ext i
    have h := scales₀.edgeScale i
    fin_cases i <;>
      norm_num [table,Poly.e,Poly.L,Poly.r,Poly.c₁,Poly.c₂,Poly.cx,Poly.sx,Poly.cy,Poly.sy,Poly.cz,Poly.sz,
        Poly.dx,Poly.nx,Poly.dy,Poly.ny,Poly.dz,Poly.nz,Poly.sq,ht,hu,hv,S₀] at h ⊢ <;> linarith
  exact congrArg₂ (fun X K => Scene.mk X K _ _) X Q |>.trans
    (congrArg₂ (fun w l => Scene.mk _ _ w l) W L')

end PlanarStar
