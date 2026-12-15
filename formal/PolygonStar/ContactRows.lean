import PolygonStar.Lift
import PolygonStar.ContactData

noncomputable section
namespace PolygonStar.Contact
open Real Finset PlanarStar
open PlanarStar.Panel (Vec)
open Margins (real_sq)
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

def vector (p : Site) (c : Vec 3) (z : Vec 2) : Fin 5 → ℝ :=
  ![c 0,c 1/(r.real p)^2,c 2/(s.real p)^2,z 0,z 1]

def point (β γ : ℝ) (c : Vec 3) (z : Vec 2) (i : Fin 3) : ℝ :=
  kernel (θ β γ) c i - 2/3*PlanarStar.dot z (θ β γ i)

namespace Setup
variable {p : Site} {β γ : ℝ} (S : Setup p β γ) (c : Vec 3) (z : Vec 2)

lemma rowX (p : Site) :
    testRow p (vector p c z) X = PlanarStar.dot z 0 := by
  simpa using rays_dot (ray₀ p) (vector p c z) z rfl rfl

include S
lemma rowY :
    testRow p (vector p c z) Y = (r.real p)^2*PlanarStar.dot z (2*γ) :=
  rays_dot S.ray₁ _ _ rfl rfl

lemma rowZ :
    testRow p (vector p c z) Z = (s.real p)^2*PlanarStar.dot z (π+2*β) :=
  rays_dot S.ray₂ _ _ rfl rfl

lemma rowF :
    testRow p (vector p c z) F = 1320*point β γ c z 0 := by
  have hr := S.rp
  have hs := S.sp
  unfold F
  rw [row_eq _ _ _ _ _ X (by intro i hi; interval_cases i <;> rfl),rowX,
      S.kern₁,S.kern₂]
  simp only [show vector p c z 2 = c 2 / (s.real p)^2 from rfl,point]
  norm_num [kernel,θ,Fin.sum_univ_succ,vector,G_diag]
  field_simp
  ring

lemma rowH :
    testRow p (vector p c z) H = 1320*(r.real p)^2*point β γ c z 1 := by
  have hr := S.rp
  have hs := S.sp
  unfold H
  rw [row_eq _ _ _ _ _ Y (by intro i hi; interval_cases i <;> rfl),S.rowY,
      S.kern₁,S.kern₃]
  simp only [show vector p c z 2 = c 2 / (s.real p)^2 from rfl,point]
  norm_num [kernel,θ,Fin.sum_univ_succ,vector,G_diag,real_sq]
  rw [G_symm (2*γ) 0]
  field_simp
  ring

lemma rowL :
    testRow p (vector p c z) L = 1320*(s.real p)^2*point β γ c z 2 := by
  have hr := S.rp
  have hs := S.sp
  unfold L
  rw [row_eq _ _ _ _ _ Z (by intro i hi; interval_cases i <;> rfl),S.rowZ,
      S.kern₂,S.kern₃]
  simp only [show vector p c z 2 = c 2 / (s.real p)^2 from rfl,point,kernel,
    show θ β γ 2 = π+2*β from rfl]
  norm_num [θ,Fin.sum_univ_succ,vector,G_diag,real_sq]
  rw [G_symm (π+2*β) 0,G_symm (π+2*β) (2*γ)]
  field_simp
  ring

lemma main_eq :
    mainPart (vector p c z) (1320*point β γ c z 0)
      (1320*(r.real p)^2*point β γ c z 1) (1320*(s.real p)^2*point β γ c z 2)
      (PlanarStar.dot z 0) ((r.real p)^2*PlanarStar.dot z (2*γ))
      ((s.real p)^2*PlanarStar.dot z (π+2*β)) =
        1320*gram G (θ β γ) c := by
  have hr := S.rp
  have hs := S.sp
  simp [mainPart,point,vector,gram_eq,Fin.sum_univ_succ]
  change c 0 * ((1320*(kernel (θ β γ) c 0 - 2/3*PlanarStar.dot z 0))+880*PlanarStar.dot z 0)
      + c 1/(r.real p)^2 * (1320*(r.real p)^2*
        (kernel (θ β γ) c 1 - 2/3*PlanarStar.dot z (2*γ))+880*((r.real p)^2*PlanarStar.dot z (2*γ)))
      + c 2/(s.real p)^2 * (1320*(s.real p)^2*
        (kernel (θ β γ) c 2 - 2/3*PlanarStar.dot z (π+2*β))+880*((s.real p)^2*PlanarStar.dot z (π+2*β)))
      = 1320*(c 0*kernel (θ β γ) c 0 + (c 1*kernel (θ β γ) c 1 + c 2*kernel (θ β γ) c 2))
  field_simp
  ring

end Setup
end PolygonStar.Contact
